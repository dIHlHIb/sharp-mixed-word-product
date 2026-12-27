import Execution
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

def Sign (d : Int) := d = 1 ∨ d = -1

theorem direction (x : Int) : ∃ d, Sign d ∧ d*x = mag x := by
  by_cases h : 0 ≤ x
  · exact ⟨1,.inl rfl,by rw [Int.one_mul,mag_pos h]⟩
  exact ⟨-1,.inr rfl,by unfold mag; omega⟩

theorem Sign.mul {d e} (s : Sign d) (t : Sign e) : Sign (d*e) := by
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> unfold Sign <;> decide

theorem Sign.inv {d} (s : Sign d) (x : Int) : d*(d*x) = x := by
  rcases s with rfl|rfl <;> omega

theorem Sign.abs {d} (s : Sign d) (x : Int) : mag (d*x) = mag x := by
  rcases s with rfl|rfl <;> unfold mag <;> omega

structure Offsets (q I J K M N : Int) : Prop where
  high : 0 < I ∧ I%2=0 ∧ 0 ≤ J ∧ J%2=0
  lows : 0 ≤ K ∧ 2*K < q ∧ q ≤ M ∧ M ≤ 2*q-2 ∧ M%2=0 ∧ q < N ∧ N ≤ 2*q-2

theorem offsets (s : Base q H a b c) (i : Inputs q H a X l Y m n)
    (ex : H < X) (ln : c*H < mag (l*n)) :
    ∃ I J K M N, Offsets q I J K M N ∧ X = (q+I)*a ∧ Y = (q+J)*a ∧
      mag l = (q-K)*b ∧ mag m = M*b ∧ mag n = N*c := by
  have t := caps s i
  obtain ⟨wl,_,wm,wn⟩ := i.words
  have := t.low; have := t.mid; have := t.last
  rw [mag_mul,← s.squares.2.1] at ln
  have nn : b < mag n := by
    apply Int.not_le.mp
    intro low
    exact Int.not_le.mpr ln (Int.mul_le_mul t.low.1 low (nonneg _) (Int.le_of_lt s.pa.pos))
  have mm := t.tight nn
  have ll : a < 2*mag l := by
    have w := Int.mul_le_mul_of_nonneg_left (show mag n ≤ 2*b by have := s.pc.pos; omega) (nonneg l)
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt s.pb.pos)
    normInt
  obtain ⟨u,xu⟩ := t.x.2.2
  obtain ⟨v,yv⟩ := t.y.2.2
  obtain ⟨k,lk⟩ := wl.abs.grid s.prec s.pb (by rw [← s.ab,mag_pos (nonneg _)]; omega)
  obtain ⟨j,mj⟩ := wm.abs.grid s.prec s.pb.double (by rw [Int.mul_left_comm,← s.ab,mag_pos (nonneg _)]; omega)
  obtain ⟨w,nw⟩ := wn.abs.grid s.prec s.pc.double (by rw [Int.mul_left_comm,← s.bc,mag_pos (nonneg _)]; omega)
  have xi : q < 2*u := Int.lt_of_mul_lt_mul_right (a:=a) (by rw [← s.ha]; normInt) (Int.le_of_lt s.pa.pos)
  have yj : q ≤ 2*v := Int.le_of_mul_le_mul_right (a:=a) (by have := i.ly; rw [← s.ha]; normInt) s.pa.pos
  have kl : k ≤ q := Int.le_of_mul_le_mul_right (a:=b) (by rw [← s.ab]; normInt) s.pb.pos
  have kh : q < 2*k := Int.lt_of_mul_lt_mul_right (a:=b) (by rw [← s.ab]; normInt) (Int.le_of_lt s.pb.pos)
  have jl : q ≤ 2*j := Int.le_of_mul_le_mul_right (a:=b) (by rw [← s.ab]; normInt) s.pb.pos
  have jh : 2*j ≤ 2*q-2 := Int.le_of_mul_le_mul_right (a:=b) (by
    rw [Int.sub_mul,Int.mul_assoc 2 q,← s.ab]; normInt) s.pb.pos
  have nl : q < 2*w := Int.lt_of_mul_lt_mul_right (a:=c) (by rw [← s.bc]; normInt) (Int.le_of_lt s.pc.pos)
  have nh : 2*w ≤ 2*q-2 := Int.le_of_mul_le_mul_right (a:=c) (by
    rw [Int.sub_mul,Int.mul_assoc 2 q,← s.bc]; normInt) s.pc.pos
  have := s.prec.even
  refine ⟨2*u-q,2*v-q,q-k,2*j,2*w,⟨by omega,by omega⟩,?_⟩
  normInt
end Binary
#print axioms Binary.offsets
