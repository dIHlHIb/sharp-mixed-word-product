import Std

/-! Sections 2–4 in common integral units. The two operand units
may differ. All products, sums and residuals use the product unit. -/
namespace Losses
-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  omega))

-- S is any exact sum transform. We make its conservation hypothesis
-- explicit. The proof also works with arbitrary exponent gaps after
-- choosing a common power-of-two denominator.
abbrev Sum := Int → Int → Int × Int
def Exact (S : Sum) := ∀ a b, (S a b).1 + (S a b).2 = a+b

-- The discarded suffix is included as the last component.
def compress (S : Sum) (e₁ e₂ e₃ e₄ : Int) : Int × Int × Int :=
  let (p,g) := S e₁ e₂
  if g = 0 then
    let (q,f) := S p e₃
    if f = 0 then
      let (r,s) := S q e₄
      (r,s,0)
    else
      let (r,s) := S f e₄
      (q,r,s)
  else
    let (q,f) := S g e₃
    if f = 0 then
      let (r,s) := S q e₄
      (p,r,s)
    else
      (p,q,f+e₄)

theorem compress_exact (S : Sum) (h : Exact S) (a b c d : Int) :
    let (r,s,T) := compress S a b c d
    r+s+T = a+b+c+d := by
  have hab := h a b
  have hpc := h (S a b).1 c
  have hgc := h (S a b).2 c
  have := h (S (S a b).1 c).1 d
  have := h (S (S a b).1 c).2 d
  have := h (S (S a b).2 c).1 d
  simp only [compress]
  split <;> split <;> omega

-- F is the single rounding on a product-grid expression. Products
-- are split into their rounded head and the exact difference.
def reverseSum (S : Sum) (H v t C Z : Int) : Int × Int :=
  let (j,e₄) := S C Z
  let (k,e₃) := S t j
  let (i,e₂) := S v k
  let (e₀,e₁) := S H i
  let (r₁,r₂,T) := compress S e₁ e₂ e₃ e₄
  (e₀+r₁+r₂,T)

theorem reverse_exact (S : Sum) (h : Exact S) (H v t C Z : Int) :
    let (R,T) := reverseSum S H v t C Z
    R+T = H+v+t+C+Z := by
  have h₄ := h C Z
  have h₃ := h t (S C Z).1
  have h₂ := h v (S t (S C Z).1).1
  have h₁ := h H (S v (S t (S C Z).1).1).1
  have ht := compress_exact S h (S H (S v (S t (S C Z).1).1).1).2
    (S v (S t (S C Z).1).1).2 (S t (S C Z).1).2 (S C Z).2
  simp only [reverseSum] at *
  omega

def balance (S : Sum) (F : Int → Int) (X l Y m n : Int) : Prop :=
  let H := F (X*Y)
  let L := X*Y-H
  let A := F (X*m)
  let a := X*m-A
  let B := F (l*Y)
  let b := l*Y-B
  let (w,d) := S A B
  let (v,t) := S L w
  let C := F (l*m+d)
  let D := F (X*n+b)
  let Z := F (D+a)
  let (R,T) := reverseSum S H v t C Z
  (X+l)*(Y+m+n)-R = l*n+(l*m+d-C)+(X*n+b-D)+(D+a-Z)+T

theorem five_losses (S : Sum) (h : Exact S) (F : Int → Int) (X l Y m n : Int) :
    balance S F X l Y m n := by
  generalize hH : F (X*Y) = H
  let A := F (X*m)
  let B := F (l*Y)
  let w := (S A B).1
  let v := (S (X*Y-H) w).1
  let t := (S (X*Y-H) w).2
  let C := F (l*m+(S A B).2)
  let D := F (X*n+(l*Y-B))
  let Z := F (D+(X*m-A))
  have hab := h A B
  have hlw := h (X*Y-H) w
  have hw := reverse_exact S h H v t C Z
  unfold balance
  rw [hH]
  dsimp only [A,B,w,v,t,C,D,Z] at *
  rw [Int.add_mul,Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_add]
  omega

-- A nonzero second remainder on a mesh m cannot have magnitude below
-- m. This is the final divisibility step in the no-truncation argument.
theorem grid_zero {m f : Int} (hm : 0 < m) (hf : -m < f ∧ f < m) (hd : m ∣ f) :
    f = 0 := by
  obtain ⟨j,rfl⟩ := hd
  have h₁ := Int.lt_of_mul_lt_mul_left (show m*(-1) < m*j by omega) (Int.le_of_lt hm)
  have h₂ := Int.lt_of_mul_lt_mul_left (show m*j < m*1 by omega) (Int.le_of_lt hm)
  rw [show j = 0 by omega, Int.mul_zero]

-- Explicit example with exact sums and all zero remainders.
theorem example_exact : Exact (fun a b => (a+b,0)) := by intro a b; simp

end Losses
#print axioms Losses.compress_exact
#print axioms Losses.reverse_exact
#print axioms Losses.five_losses
#print axioms Losses.grid_zero
#print axioms Losses.example_exact
