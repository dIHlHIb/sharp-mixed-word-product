import Dilation
namespace Binary
variable {k a b : Int} {F G : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem emit_scale (n : k ≠ 0) (e : ∀ z, G (k*z) = k*F z) (x y z w : Int) :
    Losses.compress (sum G) (k*x) (k*y) (k*z) (k*w) =
      let c := Losses.compress (sum F) x y z w
      (k*c.1,k*c.2.1,k*c.2.2) := by
  have test (u : Int) : k*u = 0 ↔ u = 0 := by
    constructor
    · intro h; exact Int.eq_of_mul_eq_mul_left n (by rw [h,Int.mul_zero])
    intro h; rw [h,Int.mul_zero]
  simp only [Losses.compress,sum,← Int.mul_add,← Int.mul_sub,e,test]
  split <;> split <;> simp only [Int.mul_zero]

theorem sweep_scale (n : k ≠ 0) (e : ∀ z, G (k*z) = k*F z) (h v t C Z : Int) :
    (Losses.reverseSum (sum G) (k*h) (k*v) (k*t) (k*C) (k*Z)).1 =
      k*(Losses.reverseSum (sum F) h v t C Z).1 := by
  simp only [Losses.reverseSum,sum,← Int.mul_add,← Int.mul_sub,e]
  rw [emit_scale n e]
  simp only [← Int.mul_add]

theorem result_scale (n : k ≠ 0) (e : ∀ z, G (k*z) = k*F z) (h x y u v : Int) :
    result G (k*h) (k*x) (k*y) (k*u) (k*v) = k*result F h x y u v := by
  simp only [result,fusedC,roundedZ,fusedD,crossSum,← Int.mul_add,← Int.mul_sub,e]
  exact sweep_scale n e _ _ _ _ _

theorem product_scale (n : a*b ≠ 0) (e : ∀ z, G (a*b*z) = a*b*F z) (X l Y m u : Int) :
    product G (a*X) (a*l) (b*Y) (b*m) (b*u) = a*b*product F X l Y m u := by
  have eq (x y : Int) : a*x*(b*y) = a*b*(x*y) := by normInt
  unfold product
  rw [eq,eq,eq,eq,eq]
  exact result_scale n e _ _ _ _ _
end Binary
#print axioms Binary.product_scale
