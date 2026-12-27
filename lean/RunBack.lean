import RunFront
namespace Binary
open Mixed
variable {q k : Int} {u : Row} {F : Int → Int}
local macro "identityInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero]
  try simp only [← Int.mul_assoc]
  all_goals omega))

theorem runBack (a : Precision q) (p : Power q) (pk : Power (64*k)) (f : EvenCells q F)
    (r : Nearest q F) (h : Back q k u) :
    (Losses.reverseSum (sum F) (H q k u*q*q*q*q) ((2*q+u.v)*q*q*q) 0
      ((4*q+u.C)*q*q) ((5*q-32)*q*q)).1 = returned q k u := by
  obtain ⟨c1,c2,c3,c4,c5,nj,sj,_,eq,r2⟩ := h
  have pq := p.product p
  have pc := pq.product p
  have h1 : Split F ((4*q+u.C)*q*q+(5*q-32)*q*q) ((9*q+u.j)*q*q) ((u.C-32-u.j)*q*q) := by
    apply atCell a f ⟨4,rfl⟩ .one pq c1 <;> identityInt
  have h2 : Split F (0+(9*q+u.j)*q*q) ((9*q+u.j)*q*q) 0 := by
    apply atCell a f ⟨4,rfl⟩ .one pq c2 <;> identityInt
  have h3 : Split F ((2*q+u.v)*q*q*q+(9*q+u.j)*q*q) ((2*q+u.v+8)*q*q*q) ((q+u.j)*q*q) := by
    apply atCell a f ⟨2,rfl⟩ p pq c3 <;> identityInt
  have h4 : Split F (H q k u*q*q*q*q+(2*q+u.v+8)*q*q*q)
      ((H q k u+2)*q*q*q*q) ((u.v+8)*q*q*q) := by
    apply atCell a f ⟨1,rfl⟩ p pc c4 <;> identityInt
  have h5 : Split F ((u.v+8)*q*q*q+(q+u.j)*q*q) (r₁ q u*q*q) (u.j*q*q) := by
    apply atCell a f pk .one pq c5 <;> identityInt
  have exactShort (x) (h : Short q x) : F (x*q*q) = x*q*q := by
    rw [Int.mul_assoc]; exact (r _).exactly (multiple a pq (by unfold Short at h; unfold mag; omega))
  have nz : u.j*q*q ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero nj (Int.ne_of_gt p.pos)) (Int.ne_of_gt p.pos)
  simp only [Losses.reverseSum,sum]
  rw [h1.2,h1.1,h2.2,h2.1,h3.2,h3.1,h4.2,h4.1]
  simp only [Losses.compress,sum]
  rw [h5.2,h5.1,if_neg nz,Int.add_zero,exactShort _ sj,Int.sub_self,if_pos rfl]
  simp only
  rw [show u.j*q*q+(u.C-32-u.j)*q*q = r₂ u*q*q by rw [← eq]; identityInt,exactShort _ r2]
  unfold returned R; identityInt
end Binary
#print axioms Binary.runBack
