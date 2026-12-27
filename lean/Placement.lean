import Offsets
namespace Binary
variable {q U V W x y d f : Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem Round.orient (r : Round q x y) (p : Sign d) : Round q (d*x) (d*y) := by
  rcases p with rfl|rfl
  · simpa
  simp only [Int.neg_mul,Int.one_mul]
  refine ⟨r.word.neg,fun z w => ?_⟩
  have := r.near _ w.neg; unfold mag at *; omega

theorem Round.positive (r : Round q x y) (a : Precision q) (h : 0 ≤ x) : 0 ≤ y := by
  have := r.near _ (Word.zero a)
  unfold mag at this; omega

structure Place (q f A t : Int) : Prop where
  prod : t = f-q*A
  low : q ≤ 2*A
  even : q ≤ A → A%2=0
  half : A < q ∨ f < q*q → -q ≤ 2*t ∧ 2*t ≤ q
  small : f < 2*q*q → -q ≤ t ∧ t ≤ q
  large : 2*q*q ≤ f → A%4=0 ∧ -(2*q) ≤ t ∧ t ≤ 2*q

theorem place (s : Scale q U V W) (r : Round q x y) (e : x = f*W)
    (lo : q*V ≤ 2*x) (hi : x ≤ 4*U) :
    ∃ A t, y = A*V ∧ x-y = t*W ∧ Place q f A t := by
  obtain ⟨_,_,_⟩ := s.bounds
  have a := s.prec
  have uq := s.uv
  have xp : 0 ≤ x := by omega
  have yp := r.positive a xp
  have up : q*V ≤ 2*y := by
    rw [← mag_pos xp] at lo
    simpa only [mag_pos yp] using r.carry a s.pv lo
  obtain ⟨A,hA⟩ := r.word.grid a s.pv (by rw [mag_pos yp]; exact up)
  rw [Int.mul_comm] at hA
  let t := f-q*A
  have eq : x-y = t*W := by rw [e,hA,s.vw]; unfold t; normInt
  have abs : mag (x-y) = mag t*W := by rw [eq,mag_mul,mag_pos (Int.le_of_lt s.pw.pos)]
  have magx := mag_pos xp; have magy := mag_pos yp
  have low : q ≤ 2*A := Int.le_of_mul_le_mul_right (a:=V) (by normInt) s.pv.pos
  have high (k) (h : k*q ≤ A) : q*(k*V) ≤ y := by
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pv.pos); normInt
  have mesh (k) (p : Power (k*V)) (h : q*(k*V) ≤ 2*y) : k ∣ A := by
    obtain ⟨j,hj⟩ := r.word.grid a p (by rw [magy]; exact h)
    exact ⟨j,Int.eq_of_mul_eq_mul_right (Int.ne_of_gt s.pv.pos) (by normInt)⟩
  refine ⟨A,t,hA,eq,⟨rfl,low,?_,?_,?_,?_⟩⟩
  · intro b
    have le := high 1 (by omega)
    obtain ⟨j,hj⟩ := mesh 2 s.pv.double (by normInt)
    omega
  · intro alt
    have z : 2*mag (x-y) ≤ V := by
      rcases alt with h|h
      · apply r.outputError a s.pv
        rw [magy,hA]; exact Int.mul_lt_mul_of_pos_right h s.pv.pos
      apply r.error a s.pv
      rw [magx,e,s.vw,← Int.mul_assoc]; exact Int.le_of_lt (Int.mul_lt_mul_of_pos_right h s.pw.pos)
    rw [abs,s.vw,← Int.mul_assoc] at z
    have := Int.le_of_mul_le_mul_right z s.pw.pos
    unfold mag at this; omega
  · intro h
    have z := r.error a s.pv.double (by
      rw [magx,e,Int.mul_left_comm,s.vw,← Int.mul_assoc,← Int.mul_assoc]
      exact Int.le_of_lt (Int.mul_lt_mul_of_pos_right h s.pw.pos))
    rw [abs,s.vw,← Int.mul_assoc,← Int.mul_assoc] at z
    have := Int.le_of_mul_le_mul_right z s.pw.pos
    unfold mag at this; omega
  intro h
  have xx : q*(4*V) ≤ 2*mag x := by
    have z := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt s.pw.pos)
    rw [magx,e,s.vw]; normInt
  have yy := r.carry a s.pv.four xx
  obtain ⟨j,hj⟩ := mesh 4 s.pv.four (by rw [magy] at yy; exact yy)
  have z := r.error a s.pv.four (by rw [magx,Int.mul_left_comm,← s.uv]; exact hi)
  rw [abs,s.vw,← Int.mul_assoc,← Int.mul_assoc] at z
  have := Int.le_of_mul_le_mul_right z s.pw.pos
  unfold mag at this; omega
end Binary
#print axioms Binary.place
