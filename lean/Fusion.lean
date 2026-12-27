import CrossWords
namespace Binary
variable {q U V W x y I J K M L R A B t z S : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

def ExactDiff (q A B σ τ g : Int) :=
  σ ≠ τ → (∃ w : Int, A-B = 2*w ∧ 0 < w ∧ w < q) → g = 0

theorem difference (s : Scale q U V W) (r : Nearest q F)
    (d : TwoWords q V W x y I J K M L R A B t z F) (S : Int) :
    ∃ g, (L*R)*(F x+F y-crossSum F x y) = g*V ∧ ExactDiff q A B (S*L) (S*R) g := by
  have fx : F x = R*(A*V) := by rw [← d.Aeq,d.signR.inv]
  have fy : F y = L*(B*V) := by rw [← d.Beq,d.signL.inv]
  have dv : V ∣ F x + F y := ⟨R*A+L*B,by rw [fx,fy]; normInt⟩
  obtain ⟨j,hj⟩ := Int.dvd_sub dv ((r _).grid s.prec s.pv dv)
  unfold crossSum
  refine ⟨L*R*j,by rw [hj]; normInt,?_⟩
  rintro ne ⟨w,eq,lo,hi⟩
  have op : L = -R := by
    have : L ≠ R := fun h => ne (by rw [h])
    have := d.signL; have := d.signR; unfold Sign at *; omega
  have rep : F x+F y = (R*w)*(2*V) := by
    rw [fx,fy,op,Int.neg_mul,← Int.sub_eq_add_neg,← Int.mul_sub,← Int.sub_mul,eq]
    normInt
  have word : Word q (F x+F y) := by
    rw [rep]; apply multiple s.prec s.pv.double
    rw [d.signR.abs]; unfold mag; omega
  have e := (r _).exactly word
  have j0 := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt s.pv.pos)
    (show V*j = V*0 by omega)
  rw [j0,Int.mul_zero]

theorem forced {u} (s : Scale q U V W) (r : Nearest q F) (h : W < err F u) :
    2*V < mag u ∧ 4*W ∣ F u := by
  have large : 2*V < mag u := Int.not_le.mp (fun e => Int.not_le.mpr h (small s r e))
  exact ⟨large,(r u).word.grid s.prec s.pw.four
    ((r u).carry s.prec s.pw.four (by rw [Int.mul_left_comm,← s.vw]; omega))⟩

theorem fusion {u g : Int} (s : Scale q U V W) (r : Nearest q F)
    (d : TwoWords q V W x y I J K M L R A B t z F)
    (eq : (L*R)*(F x+F y-crossSum F x y) = g*V)
    (prod : q*((L*R)*u) = (q-K)*M*W)
    (h : W < err F (preC F x y u)) (h' : err F (preC F x y u) ≤ 2*W) :
    ∃ e, (2*q*q ≤ (q-K)*M+g*q*q ∨ (q-K)*M+g*q*q ≤ -(2*q*q)) ∧
      (∃ j : Int, (q-K)*M+g*q*q = 4*j*q+e) ∧ -2*q ≤ e ∧ e ≤ 2*q ∧
      q*err F (preC F x y u) = mag e*W := by
  let Z := (q-K)*M+g*q*q
  let C := preC F x y u
  have sg := d.signL.mul d.signR
  have cp : q*((L*R)*C) = Z*W := by
    unfold C Z preC
    rw [Int.mul_add,eq,Int.mul_add,prod,s.vw]; normInt
  obtain ⟨large,j,hj⟩ := forced s r h
  change 2*V < mag C at large
  change F C = 4*W*j at hj
  have big : 2*q*q < mag Z := by
    have w := Int.mul_lt_mul_of_pos_left large s.prec.pos
    have a := congrArg mag cp
    rw [mag_mul,mag_pos (Int.le_of_lt s.prec.pos),sg.abs,mag_mul,mag_pos (Int.le_of_lt s.pw.pos)] at a
    rw [s.vw] at w
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt s.pw.pos)
    normInt
  let e := Z-4*(L*R*j)*q
  have ec : q*((L*R)*(C-F C)) = e*W := by
    rw [Int.mul_sub,Int.mul_sub,cp,hj]; unfold e; normInt
  have a := congrArg mag ec
  rw [mag_mul,mag_pos (Int.le_of_lt s.prec.pos),sg.abs,mag_mul,mag_pos (Int.le_of_lt s.pw.pos)] at a
  have small : mag e ≤ 2*q := by
    have w := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt s.prec.pos)
    apply Int.le_of_mul_le_mul_right _ s.pw.pos
    change q*mag (C-F C) ≤ _ at w
    normInt
  refine ⟨e,?_,⟨L*R*j,by change Z = _; unfold e; omega⟩,?_,?_,a⟩
  · change 2*q*q ≤ Z ∨ Z ≤ _
    unfold mag at big; omega
  all_goals unfold mag at small; omega
end Binary
#print axioms Binary.difference
#print axioms Binary.fusion
