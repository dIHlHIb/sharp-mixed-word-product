import Obstruction

/-! Sections 4–6. Reduction from the paper's size, compression and
rounding estimates to a strict coefficient bound. The hypotheses
are stated independently of any supposed violation of the bound. -/
namespace Upper
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

-- W is an arbitrary positive common scale. P denotes W times the
-- positive exact product. E denotes W q³ times the absolute error.
-- l, c, d, z, T are W q³ times the magnitudes of the five losses.
-- The branches correspond to XY ≥ 3/2 and XY < 3/2, respectively.
structure Large (q W P c d z T : Int) : Prop where
  product : 3*(q-1)*(q-2)*W ≤ 2*q*q*P
  rounding : c ≤ 4*W ∧ d ≤ 4*W ∧ z ≤ 4*W
  compress : T ≤ 3*W ∧ (T=0 ∨ c ≤ W ∨ z ≤ W)

structure Small (q W P l c d z T : Int) : Prop where
  product : (2*q-1)*(q-2)*W ≤ 2*q*q*P
  rounding : c ≤ 2*W ∧ d ≤ 2*W ∧ z ≤ 4*W
  compress : 2*T ≤ 3*W ∧ (T=0 ∨
    ((2*c ≤ W ∨ 2*z ≤ W) ∧ (T ≤ W ∨ (c ≤ 2*W ∧ z ≤ 2*W))))
  localData : T=0 → W < l → W < c → W < d → 2*W < z →
    ∃ I J K M N A B a b D σ τ g e : Int,
      Local q I J K M N A B a b D σ τ g e ∧
      (q+I-1)*(q+J-2)*W ≤ q*q*P ∧
      q*l ≤ (2*q-2*K)*W ∧ q*c = (e.natAbs:Int)*W

structure Budget (q W P E l c d z T : Int) : Prop where
  positive : 0 < W ∧ 0 < P
  losses : E ≤ l+c+d+z+T
  omitted : q*l ≤ (2*q-2)*W
  cases : Large q W P c d z T ∨ Small q W P l c d z T

variable {q t W P E l c d z T I J : Int}

private theorem largeProduct (f : Format q t) (hw : 0 < W)
    (hp : 3*(q-1)*(q-2)*W ≤ 2*q*q*P) : 14*q*W < (10*q-t)*P := by
  have hq := f.size
  have ht := f.high
  have hq' : 0 < q := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hq')
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hw)
  have h3 : 183*W ≤ 128*P := by
    apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hq' hq')
    polys
  have h4 := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hq')
  have h5 := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ P by omega)
  have h6 := Int.mul_pos hq' hw
  polys

private theorem smallProduct (f : Format q t) (hw : 0 < W)
    (hp : (2*q-1)*(q-2)*W ≤ 2*q*q*P) :
    (19*q-4)*W < 2*((10*q-t)*P) := by
  have hq := f.size
  have ht := f.high
  have hn := f.low
  have hq' : 0 < q := by omega
  have h1 : (2*q-5)*W ≤ 2*q*P := by
    apply Int.le_of_mul_le_mul_left _ hq'
    polys
  have h2 := Int.mul_le_mul_of_nonneg_left h1 (show 0 ≤ 10*q-t by omega)
  have h3 := Int.mul_lt_mul_of_pos_right (show 2*t+46 < q by omega) hw
  have h4 := Int.mul_lt_mul_of_pos_left h3 hq'
  have h5 := Int.mul_pos (show 0 < t by omega) hw
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hq')
  polys

-- The putative large error forces both leading words close to 1.
private theorem offsets (f : Format q t) (hw : 0 < W)
    (hi : 0 < I) (hj : 0 ≤ J) (hp : (q+I-1)*(q+J-2)*W ≤ q*q*P)
    (he : (10*q-t)*P ≤ 10*q*W) : 2*(I+J) < t := by
  have hq := f.size
  have ht := f.high
  have hn := f.low
  have hq' : 0 < q := by omega
  have ht' : 0 < t := by omega
  by_cases hh : t ≤ 2*(I+J)
  · have h1 := Int.mul_le_mul_of_nonneg_right hh (show 0 ≤ q-2 by omega)
    have h2 := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hq')
    have h3 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt ht')
    have h4 : 7*t*q ≤ 64*((I+J)*(q-2)-3*q) := by polys
    have h5 := Int.mul_le_mul_of_nonneg_right h4 (Int.le_of_lt hw)
    have h6 := Int.mul_nonneg (Int.le_of_lt hi) hj
    have h7 := Int.mul_nonneg (show 0 ≤ I*J+J by omega) (Int.le_of_lt hw)
    have h8 : 7*t*W ≤ 64*q*(P-W) := by
      apply Int.le_of_mul_le_mul_left _ hq'
      polys
    have h9 := Int.mul_pos ht' hw
    have h10 : W < P := Int.lt_of_mul_lt_mul_left
      (show q*W < q*P by polys) (Int.le_of_lt hq')
    have := Int.mul_le_mul_of_nonneg_right ht (show 0 ≤ P-W by omega)
    polys
  · omega

-- Δ in units of 1/(qW). Retain the tighter bound when Y > 1.
private theorem deficit (f : Format q t) (hw : 0 < W)
    (hi : 0 < I) (hie : I%2=0) (hj : 0 ≤ J) (hje : J%2=0)
    (hp : (q+I-1)*(q+J-2)*W ≤ q*q*P) :
    let Δ := 10*q*W-(10*q-t)*P
    3*Δ ≤ 7*t*W ∧ (0 < J → Δ ≤ t*W) := by
  have hq := f.size
  have ht := f.high
  have hn := f.low
  have hq' : 0 < q := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right (show q+1 ≤ q+I-1 by omega)
    (show 0 ≤ q+J-2 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left (show q-2 ≤ q+J-2 by omega)
    (show 0 ≤ q+1 by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right (Int.le_trans h2 h1) (Int.le_of_lt hw)
  have h4 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hw)
  have h5 : 16*q*(W-P) ≤ 17*W := by
    apply Int.le_of_mul_le_mul_left _ hq'
    polys
  have h6 := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hw)
  dsimp
  by_cases he : W ≤ P
  · have := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ 10*q-t by omega)
    exact ⟨by polys,fun _ => by polys⟩
  have := Int.mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ W-P by omega)
  refine ⟨by polys,?_⟩
  intro hh
  have h7 := Int.mul_le_mul_of_nonneg_left (show q ≤ q+J-2 by omega)
    (show 0 ≤ q+1 by omega)
  have h8 := Int.mul_le_mul_of_nonneg_right (Int.le_trans h7 h1) (Int.le_of_lt hw)
  have h9 := Int.mul_lt_mul_of_pos_left (show P < W by omega) (Int.mul_pos hq' hq')
  polys


-- Since t² ≥ q, this implies the strict relative coefficient bound
-- 10−sqrt(u) with u=1/q. No division or rounding of the bound.
theorem strict (f : Format q t) (h : Budget q W P E l c d z T) :
    q*E < (10*q-t)*P := by
  obtain ⟨⟨hw,_⟩,hl,ho,hcase⟩ := h
  have hq := f.size
  have hq' : 0 < q := by omega
  have h0 := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt hq')
  have h1 : l < 2*W := Int.lt_of_mul_lt_mul_left
    (show q*l < q*(2*W) by polys) (Int.le_of_lt hq')
  rcases hcase with hg|hs
  · obtain ⟨_,_,_⟩ := hg.rounding
    have := hg.compress
    have h2 := Int.mul_le_mul_of_nonneg_left (show E ≤ 14*W by omega) (Int.le_of_lt hq')
    have := largeProduct f hw hg.product
    polys
  have hu := smallProduct f hw hs.product
  have hv := hs.compress
  obtain ⟨hc,hd,hz⟩ := hs.rounding
  by_cases he : (10*q-t)*P ≤ q*E
  · have h2 : 15*W < 2*(c+d+z+T) := by
      apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hq')
      polys
    have h3 : T=0 ∧ W < c ∧ W < d ∧ 2*W < z := by omega
    have h4 : W < l := by
      have h5 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hw)
      have h6 : 9*W < E := Int.lt_of_mul_lt_mul_left
        (show q*(9*W) < q*E by polys) (Int.le_of_lt hq')
      omega
    obtain ⟨I,J,K,M,N,A,B,a,b,D,σ,τ,g,e,hr,hp,hk,hc'⟩ :=
      hs.localData h3.1 h4 h3.2.1 h3.2.2.1 h3.2.2.2
    obtain ⟨hi,hie,hj,hje⟩ := hr.offsets
    have h5 := Int.mul_le_mul_of_nonneg_left (show E ≤ l+8*W by omega) (Int.le_of_lt hq')
    have h6 : 2*(I+J) < t := offsets f hw hi hj hp (by polys)
    obtain ⟨v,w⟩ := deficit f hw hi hie hj hje hp
    have h7 := Int.mul_le_mul_of_nonneg_left (show E ≤ l+c+6*W by omega) (Int.le_of_lt hq')
    have h8 : (distance q e+2*K)*W ≤ 10*q*W-(10*q-t)*P := by
      unfold distance; polys
    apply False.elim
    apply exclude f hr h6
    · apply Int.le_of_mul_le_mul_right _ hw
      rw [Int.mul_assoc 3]
      omega
    · intro hJ
      exact Int.le_of_mul_le_mul_right (Int.le_trans h8 (w hJ)) hw
  · omega

-- The Section 7 example at p=16 reaches the branch with four
-- large losses. Its common scale is q⁵.
private def Q : Int := 65536
private def scale := Q^5
private def product := ((Q+768)*Q+(Q-256))*((Q+774)*Q*Q+130560*Q+131046)
private def omitted := (Q-256)*131046*Q^3
private def fusedD := (2*Q-156*128)*Q^4
private def total := omitted+2*scale+fusedD+4*scale

theorem example_budget : Format Q 256 ∧
    Budget Q scale product total omitted (2*scale) fusedD (4*scale) 0 := by
  refine ⟨by constructor <;> decide,
    ⟨by decide,by decide,by decide,Or.inr ⟨by decide,by decide,by decide,?_⟩⟩⟩
  intro _ _ _ _ _
  exact ⟨768,774,256,130560,131046,132088,66050,131072,64000,196580,1,1,2,131072,
    local_example,by decide,by decide,by decide⟩

theorem example_strict : Q*total < (10*Q-256)*product :=
  strict example_budget.1 example_budget.2

end Upper
#print axioms Upper.strict
#print axioms Upper.example_budget
#print axioms Upper.example_strict
