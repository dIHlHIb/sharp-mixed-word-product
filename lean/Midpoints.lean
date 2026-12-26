import Std

/-! Integer form of the two obstructions in Section 6.
M = q M₁, E = qη, I = qα, K is the low deficit. Residues
and distances in this file have been multiplied by q. -/
namespace Midpoints
-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  omega))

def Near (x y d : Int) := -d ≤ x-y ∧ x-y ≤ d

-- The boxed condition in Section 5 gives this with d ≤ qΔ−2K.
def Fused (q M K d : Int) := ∃ z : Int, Near (q*M-K*M) ((4*z+2)*q) d

variable {q M K d I E : Int}

private theorem multiple (hq : 0 < q) {t : Int} (h : -q < t*q ∧ t*q < q) :
    t = 0 := by
  have hl := Int.lt_of_mul_lt_mul_right
    (show (-1)*q < t*q by omega) (Int.le_of_lt hq)
  have hu := Int.lt_of_mul_lt_mul_right
    (show t*q < 1*q by omega) (Int.le_of_lt hq)
  omega

-- Smaller binade. The odd product K(2j+1) and the even product
-- I(M−4z−2) would have to be less than one unit apart.
theorem smaller (hq : 0 < q) (hk : 0 ≤ K) (ho : K%2 = 1)
    (hi : 0 < I) (he : I%2 = 0) (hd : I*(d+2*K) < q)
    (hf : Fused q M K d) (j : Int) :
    ¬ Near (I*M) ((2*j+1)*q) (2*I) := by
  obtain ⟨z,ha,hb⟩ := hf
  rintro ⟨hc,hg⟩
  have := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt hi)
  have := Int.mul_le_mul_of_nonneg_left hb (Int.le_of_lt hi)
  have := Int.mul_le_mul_of_nonneg_left hc hk
  have := Int.mul_le_mul_of_nonneg_left hg hk
  have h0 := multiple hq (t:=I*(M-4*z-2)-K*(2*j+1)) (by constructor <;> polys)
  have h1 : (I*(M-4*z-2))%2 = 0 := by rw [Int.mul_emod,he]; simp
  have h2 : (K*(2*j+1))%2 = 1 := by rw [Int.mul_emod,ho]; omega
  omega

-- Larger binade. The magnitude of X*m in units u² differs from
-- the even integer M+2I by Iη. j is its mesh-4 rounding index.
theorem larger_residue (hq : 0 < q) (hi : 0 < I) (he : I%2 = 0)
    (hm : M%2 = 0) (hl : 2 ≤ E) (hu : 2*I*E < q)
    (j : Int) (a : Int) (ha : a = (M+2*I-4*j)*q-I*E)
    (hr : -2*q ≤ a ∧ a ≤ 2*q) (hlarge : q-2*I ≤ a ∨ a ≤ -(q-2*I)) :
    M%4 = 2 ∧ a = 2*q-I*E ∧ 0 < a ∧ a ≤ 2*q-2*I := by
  let c := M+2*I-4*j
  have h0 : a = c*q-I*E := ha
  have h1 := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt hi)
  have h2 : c%2 = 0 := by unfold c; omega
  have h3 : c = 2 := by
    by_cases h : c ≤ -2
    · have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hq)
      omega
    by_cases hh : 4 ≤ c
    · have := Int.mul_le_mul_of_nonneg_right hh (Int.le_of_lt hq)
      polys
    by_cases hz : c = 0
    · rw [hz,Int.zero_mul] at h0
      polys
    · omega
  rw [h3] at h0
  unfold c at h3
  refine ⟨by omega,h0,by polys,by polys⟩

-- If K were odd, the main term would be on the mesh, at least
-- two units from its midpoints. The two error budgets sum to less.
theorem larger_parity (hq : 0 < q) (hm : M%4 = 2) (he : E = 2*q-M)
    (hd : 0 ≤ K*E) (hsize : K*E+d < 2*q) (hf : Fused q M K d) : K%2 = 0 := by
  obtain ⟨z,ha,hb⟩ := hf
  let c := M-2*K-4*z-2
  have hh : -(2*q) < c*q ∧ c*q < 2*q := by
    rw [he] at hd hsize
    unfold c
    constructor <;> polys
  have hc : c = 0 := by
    have := Int.lt_of_mul_lt_mul_right hh.2 (Int.le_of_lt hq)
    have := Int.lt_of_mul_lt_mul_right (show (-2)*q < c*q by omega) (Int.le_of_lt hq)
    unfold c at *
    omega
  unfold c at hc
  omega

-- With like signs, b is nonpositive in the n direction. The bound
-- on X*n forces D+a strictly below four. D and a here use units u²/q.
theorem like_sign {N b D a : Int} (hi : 0 < I) (hn : N ≤ 2*q-2) (hpos : 0 < q+I)
    (hb : b ≤ 0) (hr : q*D ≤ (q+I)*N+b+2*q)
    (hq : 0 < q) (ha : a ≤ 2*q-2*I) : D+a < 4*q := by
  have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hpos)
  have := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt hq)
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hq)
  polys

-- With opposite signs A and B cancel. Both magnitudes are on the
-- 2u² grid, so their difference has fewer than q index units.
theorem opposite {A B : Int} (ha : 2*q ≤ A ∧ A ≤ 2*q+2*I)
    (hb : q ≤ 2*B ∧ B < 2*q) (hi : 4*I < q)
    (he : A%2 = 0 ∧ B%2 = 0) :
    ∃ w : Int, A-B = 2*w ∧ 0 < w ∧ w < q := by
  exact ⟨(A-B)/2,by omega,by omega,by omega⟩

-- Concrete admissible residues for each implication.
theorem examples :
    Fused 64 98 0 0 ∧ Fused 64 86 3 2 ∧
    (126:Int)%4 = 2 ∧ 124 = ((126:Int)+2*2-4*32)*64-2*2 ∧
    Near (64*86-3*86) ((4*20+2)*64) 2 := by
  exact ⟨⟨24,by constructor <;> decide⟩,⟨20,by constructor <;> decide⟩,
    by decide,by decide,by constructor <;> decide⟩

theorem instances :
    (∀ j : Int, ¬ Near (2*86) ((2*j+1)*64) (2*2)) ∧
    ((126:Int)%4 = 2 ∧ (124:Int) = 2*64-2*2 ∧ 0 < (124:Int) ∧ (124:Int) ≤ 2*64-2*2) ∧
    (0:Int)%2 = 0 ∧ (128:Int)+124 < 4*64 ∧
    ∃ w : Int, 128-64 = 2*w ∧ 0 < w ∧ w < 64 := by
  refine ⟨smaller (I:=2) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) examples.2.1,?_,?_,?_,?_⟩
  · exact larger_residue (q:=64) (I:=2) (E:=2) (M:=126)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      32 124 (by decide) (by decide) (by decide)
  · exact larger_parity (q:=64) (M:=126) (K:=0) (E:=2) (d:=0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨31,by constructor <;> decide⟩
  · exact like_sign (I:=2) (N:=126) (b:=0) (D:=128) (a:=124) (q:=64)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact opposite (I:=2) (q:=64) (A:=128) (B:=64)
      (by decide) (by decide) (by decide) (by decide)

end Midpoints
#print axioms Midpoints.instances
#print axioms Midpoints.smaller
#print axioms Midpoints.larger_residue
#print axioms Midpoints.larger_parity
#print axioms Midpoints.like_sign
#print axioms Midpoints.opposite
#print axioms Midpoints.examples
