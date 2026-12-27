import Products
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem omitted {K : Int} (s : Base q H a b c) (t : Caps H a b c X l Y m n)
    (lk : mag l ≤ (q-K)*b) : q*mag (l*n) ≤ (2*q-2*K)*(c*H) := by
  have hn := Int.mul_le_mul_of_nonneg_left (show mag n ≤ 2*b by have := t.last; have := s.pc.pos; omega)
    (Int.le_of_lt s.prec.pos)
  rw [Int.mul_left_comm,← s.ab] at hn
  have := Int.mul_le_mul lk hn (Int.mul_nonneg (Int.le_of_lt s.prec.pos) (nonneg _))
    (Int.le_trans (nonneg _) lk)
  rw [mag_mul,← s.squares.2.1]; normInt

theorem lowDenom {I J : Int} (s : Base q H a b c) (t : Caps H a b c X l Y m n)
    (ix : X = (q+I)*a) (jy : Y = (q+J)*a) :
    (q+I-1)*(q+J-2)*(H*H) ≤ q*q*((X+l)*(Y+m+n)) := by
  have := t.x; have := t.y; have := s.sizes
  have h := t.low; have u := t.mid; have v := t.last
  simp only [mag] at h u v
  have z := Int.mul_le_mul (show X-a ≤ X+l by omega) (show Y-2*a ≤ Y+m+n by omega)
    (by omega) (by omega)
  have w := Int.mul_le_mul_of_nonneg_left z (Int.le_of_lt (Int.mul_pos s.prec.pos s.prec.pos))
  rw [s.ha]; rw [ix,jy] at w ⊢; normInt

theorem denominator (s : Base q H a b c) (i : Inputs q H a X l Y m n) :
    Denom q (H*H) (c*H) (X*Y) ((X+l)*(Y+m+n)) (l*n) := by
  have t := caps s i
  have sz := s.prec.size
  have := t.x; have := t.y; have := s.sizes
  have qp := Int.le_of_lt s.prec.pos
  have h := t.low; have u := t.mid; have v := t.last
  simp only [mag] at h u v
  have w := Int.mul_le_mul_of_nonneg_left (show -2*a ≤ m+n by omega) qp
  have e := Int.mul_le_mul_of_nonneg_left (show -a ≤ l by omega) qp
  have x := Int.mul_le_mul_of_nonneg_left h.2 qp
  have := s.ha
  have rx : (q-1)*X ≤ q*(X+l) := by normInt
  have ry : (q-2)*Y ≤ q*(Y+m+n) := by normInt
  have tx : (2*q-1)*H ≤ 2*q*(X+l) := by
    have := Int.mul_le_mul_of_nonneg_left (show 2*H ≤ 2*X by omega) qp
    normInt
  have ty : (q-2)*H ≤ q*(Y+m+n) := by
    have := Int.mul_le_mul_of_nonneg_left i.ly.1 qp
    normInt
  refine ⟨?_,?_,?_⟩
  · intro large
    have := Int.mul_le_mul rx ry (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg qp (by omega))
    have := Int.mul_le_mul_of_nonneg_left large
      (Int.mul_nonneg (by omega : 0 ≤ q-1) (by omega : 0 ≤ q-2))
    normInt
  · have := Int.mul_le_mul tx ty (Int.mul_nonneg (by omega) (by omega))
      (Int.mul_nonneg (by omega) (by omega))
    normInt
  rw [mag_mul]
  have u' := Int.mul_le_mul_of_nonneg_left t.last qp
  rw [Int.mul_sub,Int.mul_left_comm,Int.mul_left_comm q 2 c,← s.ab,← s.bc] at u'
  have := Int.mul_le_mul t.low.1 u' (Int.mul_nonneg qp (nonneg _)) (Int.le_of_lt s.pa.pos)
  rw [← s.squares.2.1,Int.sub_mul,Int.mul_assoc 2 q,Int.mul_left_comm q a,← s.ab]
  normInt
end Binary
#print axioms Binary.denominator
