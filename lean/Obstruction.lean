import Midpoints

/-! Sections 5–6. Rounding and size conditions for the branch with
three large losses. t = ceil(sqrt(q)) is used to avoid real roots. -/
namespace Upper
open Midpoints
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

structure Format (q t : Int) : Prop where
  size : 64 ≤ q
  mod4 : q%4 = 0
  low : 8 ≤ t
  high : 8*t ≤ q
  root : (t-1)*(t-1) < q ∧ q ≤ t*t
  square : 4*t*t ≤ 5*q

private theorem ceiling (n : Nat) :
    ∃ t : Int, 0 < t ∧ (t-1)*(t-1) ≤ n ∧ (n:Int) < t*t := by
  induction n with
  | zero => exact ⟨1,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨t,h,h1,h2⟩ := ih
    by_cases e : ((n+1:Nat):Int) < t*t
    · exact ⟨t,h,by omega, e⟩
    · have := Int.mul_self_lt_mul_self (show 0 ≤ t by omega) (show t < t+1 by omega)
      exact ⟨t+1,by omega,by rw [Int.add_sub_cancel]; omega,by omega⟩

theorem format (p : Nat) (hp : 6 ≤ p) : ∃ t : Int, Format (2^p) t := by
  have h : ((2:Int)^p = 64 ∨ 128 ≤ (2:Int)^p) ∧ (2:Int)^p%4=0 := by
    induction hp with
    | refl => decide
    | step _ ih => rw [Int.pow_succ]; omega
  generalize (2:Int)^p = q at *
  rcases h with ⟨e|e,hm⟩
  · subst q
    exact ⟨8,by constructor <;> decide⟩
  obtain ⟨t,ht,h1,h2⟩ := ceiling (q-1).toNat
  rw [Int.toNat_of_nonneg (show 0 ≤ q-1 by omega)] at h1 h2
  have h3 : 12 ≤ t := by
    by_cases hh : t ≤ 11
    · have := Int.mul_self_le_mul_self (show 0 ≤ t by omega) hh
      omega
    · omega
  have h4 := Int.mul_le_mul_of_nonneg_right h3 (Int.le_of_lt ht)
  exact ⟨t,by omega,hm,by omega,by polys,by omega,by polys⟩

-- X = 1+Iu, Y = 1+Ju. The low magnitudes in u², u², u³ are
-- q−K, M, N. A and B denote magnitudes in u². Their residuals a,b
-- in u³ are oriented along their respective products. D is in u³,
-- oriented along n. σ and τ compare the signs of l and m with n.
-- g is the two-sum residual in u² along lm. e is the signed C
-- rounding error along lm in u⁴. Only its magnitude will be used.
structure Local (q I J K M N A B a b D σ τ g e : Int) : Prop where
  offsets : 0 < I ∧ I%2=0 ∧ 0 ≤ J ∧ J%2=0
  lows : 0 ≤ K ∧ 2*K < q ∧ q ≤ M ∧ M ≤ 2*q-2 ∧ M%2=0 ∧ q < N ∧ N ≤ 2*q-2
  signs : (σ=1 ∨ σ= -1) ∧ (τ=1 ∨ τ= -1)
  prodA : a = (q+I)*M-q*A
  smallA : (q+I)*M < 2*q*q → A%2=0 ∧ -q ≤ a ∧ a ≤ q
  largeA : 2*q*q ≤ (q+I)*M → A%4=0 ∧ -(2*q) ≤ a ∧ a ≤ 2*q
  prodB : b = (q-K)*(q+J)-q*B
  boundsB : q ≤ 2*B ∧ B < 2*q ∧ -q ≤ b ∧ b ≤ q
  meshB : q ≤ B → B%2=0
  halfB : B < q ∨ (q-K)*(q+J) < q*q → -q ≤ 2*b ∧ 2*b ≤ q
  exactSum : σ ≠ τ → (∃ w : Int, A-B = 2*w ∧ 0 < w ∧ w < q) → g = 0
  sizeC : 2*q*q ≤ (q-K)*M+g*q*q ∨ (q-K)*M+g*q*q ≤ -(2*q*q)
  meshC : ∃ j : Int, (q-K)*M+g*q*q = 4*j*q+e
  errorC : -2*q ≤ e ∧ e ≤ 2*q
  roundedD : 0 ≤ D ∧ q*D ≤ (q+I)*N+σ*b*q+2*q
  sizeZ : 4*q ≤ D+τ*a ∨ D+τ*a ≤ -(4*q)

variable {q t I J K M N A B a b D σ τ g e : Int}

def distance (q e : Int) := 2*q-(e.natAbs:Int)

private theorem fused (f : Format q t) (h : Local q I J K M N A B a b D σ τ g e) :
    Fused q M K (distance q e) := by
  obtain ⟨j,hj⟩ := h.meshC
  have hm := f.mod4
  have he : g*q*q = 4*(g*(q/4))*q := by
    rw [show 4*(g*(q/4)) = g*q by rw [Int.mul_left_comm,show 4*(q/4) = q by omega]]
  rw [he] at hj
  obtain ⟨_,_⟩ := h.errorC
  unfold distance
  by_cases hi : 0 ≤ e
  · exact ⟨j-g*(q/4),by unfold Near; constructor <;> polys⟩
  · exact ⟨j-g*(q/4)-1,by unfold Near; constructor <;> polys⟩

-- For even K the integer part of |lY|/u² is even. The perturbation
-- KJ/q is smaller than half a unit.
private theorem evenB (f : Format q t) (h : Local q I J K M N A B a b D σ τ g e)
    (hk : K%2=0) (hp : 2*K*J < q) :
    B=q+J-K ∧ b= -(K*J) ∧ B%2=0 := by
  have hq := f.size
  have hm := f.mod4
  obtain ⟨_,_,hJ,he⟩ := h.offsets
  have hK := h.lows.1
  have h0 := Int.mul_nonneg hK hJ
  have hv := h.prodB
  obtain ⟨_,_,hl,hu⟩ := h.boundsB
  have eq : b = (q+J-K-B)*q-K*J := by polys
  generalize hx : q+J-K-B = x at eq
  have hv' : -q < x*q ∧ x*q < q := by
    by_cases hb : B < q
    · obtain ⟨_,_⟩ := h.halfB (Or.inl hb)
      constructor <;> polys
    · have := h.meshB (by omega)
      have hh : x%2=0 := by omega
      have h1 : -2 < x := Int.lt_of_mul_lt_mul_right
        (show (-2)*q < x*q by omega) (by omega)
      have h2 : x < 2 := Int.lt_of_mul_lt_mul_right
        (show x*q < 2*q by polys) (by omega)
      rw [show x=0 by omega]
      omega
  have h1 := Int.lt_of_mul_lt_mul_right (show (-1)*q < x*q by omega) (show 0 ≤ q by omega)
  have h2 := Int.lt_of_mul_lt_mul_right (show x*q < 1*q by omega) (show 0 ≤ q by omega)
  rw [show x=0 by omega,Int.zero_mul] at eq
  omega


private theorem signedD (h : Local q I J K M N A B a b D σ τ g e)
    (hq : 0 < q) :
    q*D ≤ (q+I)*(2*q-2)+σ*b*q+2*q ∧ D ≤ 3*q+2*I := by
  have hI := h.offsets.1
  have hN := h.lows.2.2.2.2.2.2
  have hd := h.roundedD.2
  have h1 := Int.mul_le_mul_of_nonneg_left hN (show 0 ≤ q+I by omega)
  have h2 : σ*b ≤ q := by
    obtain ⟨_,_,_,_⟩ := h.boundsB
    rcases h.signs.1 with hh|hh <;> rw [hh] <;> omega
  have h3 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hq)
  refine ⟨by omega,Int.le_of_mul_le_mul_left ?_ hq⟩
  polys

-- The Z binade forces a large signed residual.
private theorem oriented (h : Local q I J K M N A B a b D σ τ g e)
    (hi : 4*I < q) : 4*q ≤ D+τ*a ∧ q-2*I ≤ τ*a := by
  have hp := h.offsets.1
  have hq : 0 < q := by omega
  have hd := (signedD h hq).2
  have hd' := h.roundedD.1
  have h1 := h.sizeZ
  have h2 : -(2*q) ≤ a ∧ a ≤ 2*q := by
    by_cases e : (q+I)*M < 2*q*q
    · obtain ⟨_,_,_⟩ := h.smallA e; omega
    · exact (h.largeA (by omega)).2
  rcases h.signs.2 with he|he <;> rw [he] at h1 ⊢ <;> omega

private theorem little (f : Format q t) (h : Local q I J K M N A B a b D σ τ g e)
    (hi : 4*I < q) (hi' : 2*I < t)
    (hp : 2*K*J < q) (hj : 0 < J → distance q e+2*K ≤ t)
    (hs : (q+I)*M < 2*q*q) : False := by
  have hq := f.size
  have hq' : 0 < q := by omega
  have hI := h.offsets.1
  have hIe := h.offsets.2.1
  obtain ⟨hk,_,_,_,hm,_,_⟩ := h.lows
  obtain ⟨ha,ha1,ha2⟩ := h.smallA hs
  obtain ⟨hz,hz'⟩ := oriented h hi
  have hd : 3*q ≤ D := by rcases h.signs.2 with he|he <;> rw [he] at hz <;> omega
  have hb : q-2*I ≤ σ*b := by
    have := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hq')
    have := (signedD h hq').1
    apply Int.le_of_mul_le_mul_right _ hq'
    polys
  have hb' : q < 2*b ∨ 2*b < -q := by
    rcases h.signs.1 with he|he <;> rw [he] at hb <;> omega
  have ho : K%2=1 := by
    by_cases hh : K%2=0
    · have := (evenB f h hh hp).2.1
      have := Int.mul_nonneg hk h.offsets.2.2.1
      polys
    · omega
  have hJ : 0 < J := by
    have hl := h.offsets.2.2.1
    by_cases hh : J=0
    · have h1 := Int.mul_pos (show 0 < K by omega) hq'
      have h2 := h.halfB (Or.inr (by rw [hh]; polys))
      omega
    · omega
  have hd' : I*(distance q e+2*K) < q := by
    have := Int.mul_le_mul_of_nonneg_left (hj hJ) (Int.le_of_lt hI)
    have := Int.mul_lt_mul_of_pos_right hi' (show 0 < t by omega)
    have := f.square
    polys
  have hv := smaller hq' hk ho hI hIe hd' (fused f h)
  have he : I*M = (A-M)*q+a := by have := h.prodA; polys
  rcases h.signs.2 with hτ|hτ
  · apply hv ((A-M)/2)
    rw [hτ] at hz'
    unfold Near
    rw [he,show 2*((A-M)/2) = A-M by omega,Int.add_mul,Int.one_mul]
    omega
  · apply hv ((A-M)/2-1)
    rw [hτ] at hz'
    unfold Near
    rw [he,show 2*((A-M)/2-1)+1 = A-M-1 by omega,Int.sub_mul (A-M) 1,Int.one_mul]
    omega


private theorem big (f : Format q t) (h : Local q I J K M N A B a b D σ τ g e)
    (hi : 4*I < q) (hi' : 2*I < t) (hp : 2*K*J < q)
    (ht : 3*(distance q e+2*K) ≤ 7*t) (hs : 2*q*q ≤ (q+I)*M) :
    False := by
  have hq := f.size
  have hq' : 0 < q := by omega
  have hI := h.offsets.1
  have hIe := h.offsets.2.1
  obtain ⟨hk,hk',hm1,hm2,hm,_,hn⟩ := h.lows
  obtain ⟨ha,ha1,ha2⟩ := h.largeA hs
  obtain ⟨hz,hz'⟩ := oriented h hi
  have hE : 2*q-M ≤ 2*I := by
    have := Int.mul_le_mul_of_nonneg_left hm2 (Int.le_of_lt hI)
    apply Int.le_of_mul_le_mul_left _ hq'
    polys
  have hu : 2*I*(2*q-M) < q := by
    have := Int.mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*I by omega)
    have := Int.mul_self_le_mul_self (show 0 ≤ 2*I by omega) (show 2*I ≤ t-1 by omega)
    have := f.root.1
    polys
  have hprod : a = (M+2*I-4*(A/4))*q-I*(2*q-M) := by
    rw [show 4*(A/4) = A by omega,h.prodA]
    polys
  have hlarge : q-2*I ≤ a ∨ a ≤ -(q-2*I) := by
    rcases h.signs.2 with he|he <;> rw [he] at hz' <;> omega
  obtain ⟨hr,_,hap,hau⟩ := larger_residue hq' hI hIe hm (by omega : 2 ≤ 2*q-M) hu
    (A/4) a hprod ⟨by omega,ha2⟩ hlarge
  have hτ : τ=1 := by
    rcases h.signs.2 with he|he
    · exact he
    · rw [he] at hz'
      omega
  have hd : 0 ≤ distance q e := by have := h.errorC; unfold distance; omega
  have hbound : K*(2*q-M)+distance q e < 2*q := by
    have := Int.mul_le_mul_of_nonneg_left (show 2*q-M ≤ t by omega) hk
    have := Int.mul_le_mul_of_nonneg_right (show 6*K ≤ 7*t by omega) (by omega : 0 ≤ t)
    have := f.high
    have := f.square
    polys
  have ho := larger_parity hq' hr (E:=2*q-M) (K:=K) rfl
    (Int.mul_nonneg hk (by omega)) hbound (fused f h)
  obtain ⟨_,hb,hB⟩ := evenB f h ho hp
  rw [hτ,Int.one_mul] at hz
  rcases h.signs.1 with hσ|hσ
  · have h1 := h.roundedD.2
    rw [hσ,Int.one_mul] at h1
    have h2 := Int.mul_nonneg hk h.offsets.2.2.1
    have hb' := Int.mul_nonpos_of_nonpos_of_nonneg (show b ≤ 0 by omega) (Int.le_of_lt hq')
    have := like_sign hI hn (show 0 < q+I by omega) hb' h1 hq' hau
    omega
  · have hl : 2*q ≤ A := by
      have h1 := h.prodA
      have h2 : 2*q-2 ≤ A := Int.le_of_mul_le_mul_left (by polys) hq'
      have := f.mod4
      omega
    have hh : A ≤ 2*q+2*I := by
      have h1 := h.prodA
      have := Int.mul_le_mul_of_nonneg_left hm2 (show 0 ≤ q+I by omega)
      apply Int.le_of_mul_le_mul_left _ hq'
      polys
    have hw := opposite ⟨hl,hh⟩ ⟨h.boundsB.1,h.boundsB.2.1⟩ hi ⟨by omega,hB⟩
    have hg := h.exactSum (by omega) hw
    have h1 := h.sizeC
    rw [hg] at h1
    have := Int.mul_nonneg (show 0 ≤ q-K by omega) (show 0 ≤ M by omega)
    have := Int.mul_le_mul_of_nonneg_right (show q-K ≤ q by omega) (show 0 ≤ M by omega)
    have := Int.mul_le_mul_of_nonneg_left hm2 (Int.le_of_lt hq')
    have := Int.mul_pos hq' hq'
    polys

-- No local data can meet the three necessary conditions of Section 5.
theorem exclude (f : Format q t) (h : Local q I J K M N A B a b D σ τ g e)
    (hi : 2*(I+J) < t) (ht : 3*(distance q e+2*K) ≤ 7*t)
    (hj : 0 < J → distance q e+2*K ≤ t) : False := by
  have hq := f.size
  have hI := h.offsets.1
  have hJ := h.offsets.2.2.1
  have hk := h.lows.1
  have hv := f.high
  have hs := f.square
  have hp : 2*K*J < q := by
    by_cases he : 0 < J
    · have hd : 0 ≤ distance q e := by have := h.errorC; unfold distance; omega
      have := hj he
      have := Int.mul_le_mul_of_nonneg_right (show 2*K ≤ t by omega) hJ
      have := Int.mul_lt_mul_of_pos_left (show 2*J < t by omega) (show 0 < t by omega)
      polys
    · rw [show J=0 by omega,Int.mul_zero]; omega
  by_cases he : (q+I)*M < 2*q*q
  · exact little f h (by omega) (by omega) hp hj he
  · exact big f h (by omega) (by omega) hp ht (by omega)

-- A real branch of the p=16 family, before the contradiction hypotheses.
theorem local_example : Local 65536 768 774 256 130560 131046 132088 66050
    131072 64000 196580 1 1 2 131072 := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · intro h; exact False.elim (h rfl)
  · decide
  · exact ⟨65280,by decide⟩
  · decide
  · decide
  · decide

end Upper
#print axioms Upper.format
#print axioms Upper.exclude
#print axioms Upper.local_example
