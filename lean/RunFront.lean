import Cells
namespace Binary
open Mixed
variable {q k : Int} {u : Row} {F : Int → Int}
local macro "identityInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero]
  try simp only [← Int.mul_assoc]
  all_goals omega))

def Split (F : Int → Int) (x y e : Int) := F x = y ∧ x-F x = e

theorem atCell {s m x y e d x' y' e'} (a : Precision q) (f : EvenCells q F)
    (p : Power m) (r : Power d) (b : Power s) (h : Cell q m x d y e)
    (tx : x' = x*s) (ty : y' = y*d*s) (te : e' = e*s) : Split F x' y' e' := by
  obtain ⟨l,v⟩ := choose a f p r b h
  subst x' y' e'
  exact ⟨l,by rw [l]; exact v⟩

theorem runFront (a : Precision q) (p : Power q) (f : EvenCells q F) (h : Mixed.Front q k u) :
    product F (X q k*q) (l q k) (Y q u*q*q) (m q u*q) (n q) =
    (Losses.reverseSum (sum F) (H q k u*q*q*q*q) ((2*q+u.v)*q*q*q) 0
      ((4*q+u.C)*q*q) ((5*q-32)*q*q)).1 := by
  obtain ⟨_,c1,c2,c3,c4,c5,c6,c7,c8⟩ := h
  have pq := p.product p
  have pc := pq.product p
  have h1 : Split F (X q k*q*(Y q u*q*q)) (H q k u*q*q*q*q) ((-q+36*k)*q*q*q) := by
    apply atCell a f ⟨1,rfl⟩ p pc c1 <;> identityInt
  have h2 : Split F (X q k*q*(m q u*q)) ((2*q+u.A)*q*q*q) (2*q*q*q) := by
    apply atCell a f ⟨2,rfl⟩ p pq c2 <;> identityInt
  have h3 : Split F (l q k*(Y q u*q*q)) ((q+u.B)*q*q*q) ((q-12*k)*q*q) := by
    apply atCell a f ⟨1,rfl⟩ p pq c3 <;> identityInt
  have h4 : Split F ((2*q+u.A)*q*q*q+(q+u.B)*q*q*q) ((3*q+u.w)*q*q*q) (2*q*q*q) := by
    apply atCell a f ⟨2,rfl⟩ .one pc c4 <;> identityInt
  have h5 : Split F ((-q+36*k)*q*q*q+(3*q+u.w)*q*q*q) ((2*q+u.v)*q*q*q) 0 := by
    apply atCell a f ⟨2,rfl⟩ .one pc c5 <;> identityInt
  have h6 : Split F (l q k*(m q u*q)+2*q*q*q) ((4*q+u.C)*q*q) (2*q*q) := by
    apply atCell a f ⟨2,rfl⟩ p p c6 <;> identityInt
  have h7 : Split F (X q k*q*n q+(q-12*k)*q*q) ((3*q-28)*q*q) ((2*q-156*k)*q) := by
    apply atCell a f ⟨2,rfl⟩ p p c7 <;> identityInt
  have h8 : Split F ((3*q-28)*q*q+2*q*q*q) ((5*q-32)*q*q) (4*q*q) := by
    apply atCell a f ⟨3,rfl⟩ .one pq c8 <;> identityInt
  simp only [product,result,crossSum,fusedC,roundedZ,fusedD]
  rw [h1.2,h1.1,h2.2,h3.2,h2.1,h3.1,h4.2,h4.1,h5.2,h5.1,h6.1,h7.1,h8.1]
end Binary
#print axioms Binary.runFront
