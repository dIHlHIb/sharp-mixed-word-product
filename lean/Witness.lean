import RunBack
namespace Binary
open Mixed
variable {q k : Int} {u : Row} {F : Int → Int}
local macro "identityInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero]
  try simp only [← Int.mul_assoc]
  all_goals omega))
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem divisor {x y} (p : Power y) (h : 0 < x) (dv : x ∣ y) : Power x := by
  obtain ⟨j,rfl⟩ := p
  induction j generalizing x with
  | zero =>
    have := Int.le_of_dvd (by decide : 0 < (2:Int)^0) dv
    exact ⟨0,by omega⟩
  | succ j ih =>
    obtain ⟨z,e⟩ := dv
    rw [Int.pow_succ] at e
    by_cases f : x%2 = 0
    · have w : x/2 ∣ (2:Int)^j := by
        refine ⟨z,?_⟩
        have := Int.mul_right_comm (x/2) 2 z
        rw [show x/2*2 = x by omega] at this; omega
      have v := (ih (by omega) w).double
      rwa [show 2*(x/2)=x by omega] at v
    have zz : z%2=0 := by
      have := Int.mul_emod x z 2
      rw [show x%2=1 by omega,Int.one_mul,← e] at this; omega
    apply ih h
    refine ⟨z/2,?_⟩
    have := Int.mul_assoc x (z/2) 2
    rw [show z/2*2=z by omega] at this; omega

theorem witnessInput (a : Precision q) (p : Power q) (f : EvenCells q F) (r : Nearest q F)
    (h : Mixed.Front q k u) : Admissible q (X q k*q) (l q k) (Y q u*q*q) (m q u*q) (n q) := by
  obtain ⟨c1,lo,hi,y1,y2,y3,m1,m2,m3,n1,n2,n3⟩ := h.1
  have z := a.size
  have ep := choose a f (show Power 2 from ⟨1,rfl⟩) p .one c1
  simp only [Int.mul_one] at ep
  have repr (x) (b : q ≤ x) (d : x < 2*q) (e : x%2=0) : Word q x :=
    ⟨2,⟨1,rfl⟩,Int.dvd_of_emod_eq_zero e,by unfold mag; omega⟩
  have my := (repr _ m1 m2 m3).scale p
  have qp := p.pos
  have g := Int.mul_pos qp qp
  have qq := p.product p
  refine ⟨by have t := r (X q k*q+l q k); rw [ep.1] at t; exact t,⟨⟨1,.one,⟨_,(Int.one_mul _).symm⟩,by unfold mag; omega⟩,
    ((repr _ y1 y2 y3).scale p).scale p,my,repr _ n1 n2 n3⟩,
    .inr ⟨_,qq.product p,?_⟩,.inr ⟨_,qq,?_⟩⟩
  · have := Int.mul_le_mul_of_nonneg_right y1 (Int.le_of_lt g)
    have := Int.mul_lt_mul_of_pos_right y2 g
    have := Int.mul_lt_mul_of_pos_right m2 g
    simp only [mag_mul,mag_pos (Int.le_of_lt qp),mag_pos (show 0 ≤ Y q u by omega),
      mag_pos (show 0 ≤ m q u by omega)]
    normInt
  have := Int.mul_le_mul_of_nonneg_right m1 (Int.le_of_lt qp)
  have := Int.mul_lt_mul_of_pos_right m2 qp
  have := Int.mul_lt_mul_of_pos_right n2 qp
  simp only [mag_mul,mag_pos (Int.le_of_lt qp),mag_pos (show 0 ≤ m q u by omega),
    mag_pos (show 0 ≤ n q by omega)]
  normInt

theorem witness (a : Precision q) (p : Power q) (f : EvenCells q F) (r : Nearest q F)
    (h : Shape q k u) :
    Admissible q (X q k*q) (l q k) (Y q u*q*q) (m q u*q) (n q) ∧
    product F (X q k*q) (l q k) (Y q u*q*q) (m q u*q) (n q) = returned q k u := by
  have pk : Power k := by
    rcases h.2 with ⟨_,e,_⟩|⟨_,e,_⟩
    · exact divisor p (by omega) (by rw [e]; exact Int.dvd_mul_left _ _)
    exact divisor p (by omega) (by rw [e]; exact Int.dvd_mul_left _ _)
  exact ⟨witnessInput a p f r (front h),(runFront a p f (front h)).trans
    (runBack a p ((show Power 64 from ⟨6,rfl⟩).product pk) f r (back h))⟩
end Binary
#print axioms Binary.witness
