import Inputs
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem mag_pos {x} (e : 0 ≤ x) : mag x = x := Int.natAbs_of_nonneg e

theorem Word.scale {x d} (w : Word q x) (p : Power d) : Word q (x*d) := by
  obtain ⟨k,h,⟨z,rfl⟩,e⟩ := w
  refine ⟨k*d,h.product p,⟨z,by normInt⟩,?_⟩
  rw [mag_mul,mag_pos (Int.le_of_lt p.pos),← Int.mul_assoc q]
  exact Int.mul_lt_mul_of_pos_right e p.pos

theorem cross (s : Base q H a b c) (i : Inputs q H a X l Y m n) :
    Cross q (X*m) (l*m) (X*n) := by
  have := i.lx
  have := s.ph.pos
  have xp : 0 ≤ X := by omega
  have ln := Int.mul_le_mul_of_nonneg_left (caps s i).low.1 (Int.le_of_lt s.prec.pos)
  rw [← s.ha] at ln
  have mn : q*mag n ≤ 2*mag m := by
    rcases i.last with ⟨e,e'⟩|⟨_,_,_,_,_⟩
    · simp [e,e',mag]
    omega
  constructor <;> rw [mag_mul,mag_mul,mag_pos xp]
  · rw [← Int.mul_assoc]; exact Int.mul_le_mul_of_nonneg_right (by omega) (nonneg _)
  have := Int.mul_le_mul_of_nonneg_left mn xp; normInt

theorem smallBounds (s : Base q H a b c) (r : Nearest q F) (i : Inputs q H a X l Y m n)
    (e : 2*(X*Y) < 3*(H*H)) :
    mag (F (X*m)) + mag (F (l*Y)) ≤ 4*(a*H) ∧ mag (X*n) ≤ 3*(b*H) := by
  have t := caps s i
  have := t.x; have := t.y
  obtain ⟨_,_,_,_⟩ := s.sizes
  have xp : 0 ≤ X := by omega
  have yp : 0 ≤ Y := by omega
  have ap : 0 ≤ a := by omega
  have fp := (r (X*m)).cap (i.first.word.scale s.pa.double)
    (by rw [mag_mul,mag_pos xp]; exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt i.middle) xp)
  have gp := (r (l*Y)).cap (i.words.2.1.scale s.pa)
    (by rw [mag_mul,mag_pos yp,Int.mul_comm Y]; exact Int.mul_le_mul_of_nonneg_right t.low.1 yp)
  have xh := Int.mul_le_mul_of_nonneg_left i.ly.1 xp
  have yh := Int.mul_le_mul_of_nonneg_left i.lx.1 yp
  have ht := Int.mul_nonneg (show 0 ≤ X-H by omega) (show 0 ≤ Y-H by omega)
  have le : 2*X+Y ≤ 4*H ∧ 2*X ≤ 3*H := by
    constructor <;> apply Int.le_of_mul_le_mul_right _ s.ph.pos <;> normInt
  have := Int.mul_le_mul_of_nonneg_left le.1 ap
  have := Int.mul_le_mul_of_nonneg_left le.2 (Int.le_of_lt s.pb.pos)
  have := Int.mul_le_mul_of_nonneg_left (show mag n ≤ 2*b by have := t.last; omega) xp
  rw [mag_mul,mag_pos xp]; normInt

theorem products (s : Base q H a b c) (r : Nearest q F) (i : Inputs q H a X l Y m n) :
    Front q (H*H) (a*H) (b*H) (c*H) (X*Y) (X*m) (l*Y) (l*m) (X*n) (l*n)
      ((X+l)*(Y+m+n)) F := by
  have t := caps s i
  obtain ⟨xl,xu,xg⟩ := t.x
  obtain ⟨yl,yu,yg⟩ := t.y
  obtain ⟨_,_,_,_⟩ := s.sizes
  have xp : 0 ≤ X := by omega
  have yp : 0 ≤ Y := by omega
  have hm := t.mid; have hn := t.last; have hl := t.low
  have ap : 0 ≤ a := by omega
  have bp : 0 ≤ b := by omega
  have hp : 0 ≤ H := by omega
  have xu' : X ≤ 2*H := by omega
  have yu' : Y ≤ 2*H := by omega
  have mn : mag m ≤ 2*a := by omega
  have nn : mag n ≤ 2*b := by omega
  refine ⟨⟨Int.mul_le_mul xl yl hp xp,?_,?_⟩,?_,smallBounds s r i,cross s i,by normInt,?_⟩
  · have := Int.mul_le_mul xu' yu' yp (by omega); normInt
  · obtain ⟨j,hj⟩ := xg
    obtain ⟨k,hk⟩ := yg
    refine ⟨2*j*k,?_⟩
    rw [hj,hk,← s.squares.1]; normInt
  · have := Int.mul_le_mul xu' mn (nonneg _) (by omega)
    have := Int.mul_le_mul hl.1 yu' yp ap
    have := Int.mul_le_mul hl.1 mn (nonneg _) ap
    have := Int.mul_le_mul xu' nn (nonneg _) (by omega)
    have := Int.mul_le_mul hl.1 nn (nonneg _) ap
    simp only [mag_mul,mag_pos xp,mag_pos yp]
    have := s.squares
    normInt
  simp only [mag] at hm hn hl
  constructor
  · exact Int.mul_pos (by omega) (by omega)
  have := Int.mul_le_mul (show X+l ≤ 2*H-a by omega) (show Y+m+n ≤ 2*H by omega)
    (by omega) (by omega)
  normInt
end Binary
#print axioms Binary.products
