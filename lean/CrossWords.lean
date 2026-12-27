import Placement
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

structure TwoWords (q V W x y I J K M L R A B t z : Int) (F : Int → Int) : Prop where
  signL : Sign L
  signR : Sign R
  Aeq : R*F x = A*V
  Beq : L*F y = B*V
  teq : R*(x-F x) = t*W
  zeq : L*(y-F y) = z*W
  first : Place q ((q+I)*M) A t
  second : Place q ((q-K)*(q+J)) B z
  upper : B < 2*q
  rem : -q ≤ z ∧ z ≤ q

theorem twoWords {I J K M N L R : Int}
    (s : Base q H a b c) (r : Nearest q F) (i : Inputs q H a X l Y m n)
    (o : Offsets q I J K M N) (ix : X = (q+I)*a) (jy : Y = (q+J)*a)
    (lk : mag l = (q-K)*b) (mm : mag m = M*b)
    (sl : Sign L) (sr : Sign R) (el : L*l = mag l) (em : R*m = mag m) :
    ∃ A B t z, TwoWords q (b*H) (c*H) (X*m) (l*Y) I J K M L R A B t z F := by
  have t := caps s i
  have := t.x; have := t.y; have := s.sizes
  have xp : 0 ≤ X := by omega
  have yp : 0 ≤ Y := by omega
  have ap : 0 ≤ a := by omega
  have hp : 0 ≤ H := by omega
  have lower := o.lows
  have ml : a ≤ mag m := by
    rw [s.ab,mm]; exact Int.mul_le_mul_of_nonneg_right lower.2.2.1 (Int.le_of_lt s.pb.pos)
  have ll : a ≤ 2*mag l := by
    rw [s.ab,lk,← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt s.pb.pos)
  have x : R*(X*m) = X*mag m := by rw [Int.mul_left_comm,em]
  have y : L*(l*Y) = mag l*Y := by rw [← Int.mul_assoc,el]
  have ax : R*(X*m) = (q+I)*M*(c*H) := by rw [x,ix,mm,← s.squares.2.1]; normInt
  have by' : L*(l*Y) = (q-K)*(q+J)*(c*H) := by rw [y,jy,lk,← s.squares.2.1]; normInt
  have sp := s.units.toScale
  have al : q*(b*H) ≤ 2*(R*(X*m)) := by
    have := Int.mul_le_mul i.lx.1 ml ap xp
    have := Int.mul_pos s.pa.pos s.ph.pos
    rw [← sp.uv,x]; normInt
  have bl : q*(b*H) ≤ 2*(L*(l*Y)) := by
    have := Int.mul_le_mul ll i.ly.1 hp (by have := nonneg l; omega)
    rw [← sp.uv,y]; normInt
  have bounds := (products s r i).sizes
  have ah : R*(X*m) ≤ 4*(a*H) := by have := sr.abs (X*m); simp only [mag] at this bounds; omega
  have bh : L*(l*Y) ≤ 4*(a*H) := by have := sl.abs (l*Y); simp only [mag] at this bounds; omega
  obtain ⟨A,d,fa,ta,pa⟩ := place sp ((r _).orient sr) ax al ah
  obtain ⟨B,z,fb,zb,pb⟩ := place sp ((r _).orient sl) by' bl bh
  have cap := (r (l*Y)).cap (i.words.2.1.scale s.pa)
    (by rw [mag_mul,mag_pos yp,Int.mul_comm Y]; exact Int.mul_le_mul_of_nonneg_right t.low.1 yp)
  have ya : Y*a < 2*(a*H) := by
    have := Int.mul_lt_mul_of_pos_right i.ly.2 s.pa.pos; normInt
  have hb : B < 2*q := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt sp.pv.pos)
    rw [← fb,Int.mul_assoc,← sp.uv]
    have := sl.abs (F (l*Y)); simp only [mag] at cap this; omega
  have lowB : (q-K)*(q+J) < 2*q*q := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt sp.pw.pos)
    have g := Int.mul_le_mul_of_nonneg_right t.low.1 yp
    rw [← by',y,Int.mul_assoc _ q,← sp.vw,Int.mul_assoc,← sp.uv]
    normInt
  rw [← Int.mul_sub] at ta zb
  exact ⟨A,B,d,z,sl,sr,fa,fb,ta,zb,pa,pb,hb,pb.small lowB⟩
end Binary
#print axioms Binary.twoWords
