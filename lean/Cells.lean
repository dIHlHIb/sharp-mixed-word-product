import Transforms
import Family
namespace Binary
variable {q m x y z d e : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

structure Pick (q x y m : Int) : Prop where
  power : Power m
  word : Word q y
  top : q*m < 2*y
  grid : m ∣ y
  err : 2*mag (x-y) ≤ m
  tie : 2*mag (x-y) = m → 2*m ∣ y

theorem Pick.separate (a : Precision q) (p : Pick q x y m) (w : Word q z)
    (ne : y ≠ z) : m ≤ mag (y-z) := by
  have mp := p.power.pos
  by_cases low : q*m ≤ 2*z
  · have g := w.grid a p.power (by unfold mag; omega)
    have u := Int.dvd_sub p.grid g
    have v : m ∣ mag (y-z) := by
      rcases (show mag (y-z) = y-z ∨ mag (y-z) = -(y-z) by unfold mag; omega) with h|h
      · rwa [h]
      rw [h]; exact Int.dvd_neg.mpr u
    exact Int.le_of_dvd (by unfold mag; omega) v
  have b := p.top
  have g : m ∣ y-q/2*m := Int.dvd_sub p.grid (Int.dvd_mul_left _ _)
  have eq : 2*(q/2*m) = q*m := by
    rw [← Int.mul_assoc,show 2*(q/2) = q by have := a.even; omega]
  have := Int.le_of_dvd (by omega : 0 < y-q/2*m) g
  unfold mag; omega

theorem Pick.round (a : Precision q) (p : Pick q x y m) : Round q x y := by
  refine ⟨p.word,fun z w => ?_⟩
  by_cases h : y = z
  · rw [h]; omega
  have := p.separate a w h
  have := p.err
  unfold mag at *; omega

theorem Pick.unique (a : Precision q) (p : Pick q x y m) (t : Pick q x z d) : y=z := by
  by_cases h : y = z
  · exact h
  have b1 := p.separate a t.word h
  have b2 := t.separate a p.word (Ne.symm h)
  have le := p.err; have le' := t.err
  simp only [mag] at b1 b2 le le'
  have same : m = d := by omega
  subst d
  have v := p.tie (by unfold mag; omega)
  have w := t.tie (by unfold mag; omega)
  have := p.power.pos
  rcases (show y < z ∨ z < y by omega) with e|e
  · have := Int.le_of_dvd (by omega : 0 < z-y) (Int.dvd_sub w v); omega
  have := Int.le_of_dvd (by omega : 0 < y-z) (Int.dvd_sub v w); omega

def EvenCells (q : Int) (F : Int → Int) :=
  ∀ {x y m}, Pick q x y m → F x = y

theorem cells (a : Precision q) : ∃ F, Nearest q F ∧ EvenCells q F := by
  classical
  obtain ⟨G,g⟩ := existsNearest a
  let P (x y : Int) := ∃ m, Pick q x y m
  let F (x) := if h : ∃ y, P x y then Classical.choose h else G x
  refine ⟨F,fun x => ?_,?_⟩
  · unfold F; split
    next h => obtain ⟨m,p⟩ := Classical.choose_spec h; exact p.round a
    exact g x
  intro x y m p
  have h : ∃ y, P x y := ⟨y,m,p⟩
  obtain ⟨d,t⟩ := Classical.choose_spec h
  unfold F; rw [dif_pos h]; exact t.unique a p

theorem absBound {a b : Int} (h : -b ≤ 2*a ∧ 2*a ≤ b) : 2*mag a ≤ b := by
  unfold mag; omega

theorem choose {s} (a : Precision q) (f : EvenCells q F)
    (p : Power m) (r : Power d) (u : Power s) (h : Mixed.Cell q m x d y e) :
    F (x*s) = y*d*s ∧ x*s-y*d*s = e*s := by
  obtain ⟨mp,dp,lo,hi,grid,eq,alt⟩ := h
  have sp := u.pos
  have py : 0 < y := by have := Int.mul_pos a.pos mp; omega
  have v := Int.mul_pos dp sp
  have z := Int.mul_lt_mul_of_pos_right lo v
  have b := Int.mul_lt_mul_of_pos_right hi v
  have g := Int.mul_pos py v
  have m' := (p.product r).product u
  have dv : m*d*s ∣ y*d*s := by
    obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero grid
    exact ⟨j,by rw [hj]; normInt⟩
  have pos : 0 < y*d*s := by normInt
  have diff : x*s-y*d*s = e*s := by rw [eq]; normInt
  refine ⟨f (m:=m*d*s) ⟨m',⟨_,m',dv,by rw [mag_pos (Int.le_of_lt pos)]; normInt⟩,by normInt,dv,?_,?_⟩,diff⟩
  · rw [diff,mag_mul,mag_pos (Int.le_of_lt sp),← Int.mul_assoc]
    apply Int.mul_le_mul_of_nonneg_right _ (Int.le_of_lt sp)
    have := Int.mul_pos mp dp; exact absBound (by omega)
  intro tie
  rw [diff,mag_mul,mag_pos (Int.le_of_lt sp),← Int.mul_assoc] at tie
  have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt sp) tie
  have even : y%(2*m)=0 := by unfold mag at this; omega
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero even
  exact ⟨j,by rw [hj]; normInt⟩
end Binary
#print axioms Binary.cells
#print axioms Binary.choose
