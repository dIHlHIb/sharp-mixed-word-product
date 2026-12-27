import Fusion
namespace Binary
variable {q U V W x y I J K M L R A B t z S : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem addition {v N} (s : Scale q U V W) (r : Nearest q F)
    (d : TwoWords q V W x y I J K M L R A B t z F)
    (o : Offsets q I J K M N) (ss : Sign S) (prod : q*(S*v) = (q+I)*N*W)
    (h : W < err F (preD F y v)) (h' : err F (preD F y v) ≤ 2*W)
    (zz : 2*W < err F (preZ F x y v)) :
    ∃ D, (0 ≤ D ∧ q*D ≤ (q+I)*N+S*L*z*q+2*q) ∧
      (4*q ≤ D+S*R*t ∨ D+S*R*t ≤ -(4*q)) := by
  let b := preD F y v
  let Z := preZ F x y v
  have qp := s.prec.pos
  have wp := s.pw.pos
  have eq : q*(S*b) = ((q+I)*N+S*L*z*q)*W := by
    unfold b preD
    rw [Int.mul_add,Int.mul_add,prod,show y-F y = L*(z*W) by rw [← d.zeq,d.signL.inv]]
    normInt
  have pos : 0 ≤ S*b := by
    have := o.high; have := o.lows; have := d.rem
    have sl : -q ≤ S*L*z := by rcases ss.mul d.signL with e|e <;> rw [e] <;> omega
    have b1 := Int.mul_le_mul (show q ≤ q+I by omega) (show q ≤ N by omega) (by omega) (by omega)
    have b2 := Int.mul_le_mul_of_nonneg_right sl (Int.le_of_lt qp)
    have pos : 0 ≤ (q+I)*N+S*L*z*q := by normInt
    have := Int.mul_nonneg pos (Int.le_of_lt wp)
    exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,eq]; omega) qp
  have out := ((r b).orient ss).positive s.prec pos
  obtain ⟨_,j,hj⟩ := forced s r h
  change F b = 4*W*j at hj
  let D := S*4*j
  have ed : S*F b = D*W := by rw [hj]; unfold D; normInt
  have dp := Int.le_of_mul_le_mul_right (show 0*W ≤ D*W by omega) wp
  have bd : S*F b ≤ S*b+2*W := by
    change mag (b-F b) ≤ 2*W at h'
    have := ss.abs (b-F b)
    rw [Int.mul_sub] at this
    unfold mag at h' this; omega
  have up : q*D ≤ (q+I)*N+S*L*z*q+2*q := by
    have := Int.mul_le_mul_of_nonneg_left bd (Int.le_of_lt qp)
    rw [ed,Int.mul_add,eq] at this
    apply Int.le_of_mul_le_mul_right _ wp
    normInt
  have big : 4*V < mag Z := by
    apply Int.not_le.mp; intro le
    have bb := (r Z).error s.prec s.pw.four (by rw [Int.mul_left_comm,← s.vw]; exact le)
    change 2*W < mag (Z-F Z) at zz
    omega
  have eqz : S*Z = (D+S*R*t)*W := by
    change S*(F b+(x-F x)) = _
    rw [Int.mul_add,ed,show x-F x = R*(t*W) by rw [← d.teq,d.signR.inv]]
    normInt
  rw [← ss.abs Z,eqz,mag_mul,mag_pos (Int.le_of_lt wp),s.vw,← Int.mul_assoc] at big
  have := Int.lt_of_mul_lt_mul_right big (Int.le_of_lt wp)
  unfold mag at this
  exact ⟨D,⟨dp,up⟩,by omega⟩
end Binary
#print axioms Binary.addition
