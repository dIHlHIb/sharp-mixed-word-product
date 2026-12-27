import Main
namespace Binary
variable {q x y : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem sumResidual (a : Precision q) (r : Nearest q F) (u : Word q x) (v : Word q y) :
    Word q (x+y-F (x+y)) := by
  have hu := (r (x+y)).near _ u
  have hv := (r (x+y)).near _ v
  rw [Int.add_sub_cancel] at hv
  rw [Int.add_comm x y,Int.add_sub_cancel] at hu
  rw [Int.add_comm y x] at hu
  obtain ⟨m,p,dx,bx⟩ := u
  obtain ⟨n,t,dy,by'⟩ := v
  by_cases l : m ≤ n
  · have d := Int.dvd_add dx (Int.dvd_trans (p.chain t l) dy)
    exact ⟨m,p,Int.dvd_sub d ((r _).grid a p d),by omega⟩
  have d := Int.dvd_add (Int.dvd_trans (t.chain p (by omega)) dx) dy
  exact ⟨n,t,Int.dvd_sub d ((r _).grid a t d),by omega⟩

theorem productResidual (a : Precision q) (b : Power q) (r : Nearest q F)
    (u : Word q x) (v : Word q y) : F (x*y-F (x*y)) = x*y-F (x*y) := by
  obtain ⟨m,p,⟨i,xi⟩,bx⟩ := u
  obtain ⟨n,t,⟨j,yj⟩,by'⟩ := v
  have h := p.product t
  have dv : m*n ∣ x*y := ⟨i*j,by rw [xi,yj]; normInt⟩
  have cap : mag (x*y) ≤ q*(q*(m*n)) := by
    have := Int.mul_le_mul (Int.le_of_lt bx) (Int.le_of_lt by') (nonneg y)
      (Int.le_of_lt (Int.mul_pos a.pos p.pos))
    rw [mag_mul]; normInt
  have err := (r _).error a (b.product h) cap
  have := Int.mul_pos a.pos h.pos
  exact (r _).exactly ⟨m*n,h,Int.dvd_sub dv ((r _).grid a h dv),by omega⟩
end Binary
#print axioms Binary.productResidual
#print axioms Binary.sumResidual
