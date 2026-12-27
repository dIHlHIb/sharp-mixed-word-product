import Rescale
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

def Next (q x y : Int) :=
  (x=0 ∧ y=0) ∨ ∃ d, Power d ∧ d ≤ mag x ∧ mag x < 2*d ∧ q*mag y < 2*d

structure Admissible (q X l Y m n : Int) : Prop where
  first : Round q (X+l) X
  words : Word q l ∧ Word q Y ∧ Word q m ∧ Word q n
  second : Next q Y m
  third : Next q m n

theorem Next.dilate {k} (p : Factor k) (h : Next q m n) : Next q (k*m) (k*n) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨d,u,lo,hi,b⟩
  · left; simp
  have kp := Power.pos p
  have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt kp)
  have := Int.mul_lt_mul_of_pos_left hi kp
  have := Int.mul_lt_mul_of_pos_left b kp
  right
  refine ⟨mag k*d,Power.product p u,?_⟩
  rw [mag_mul,mag_mul]; normInt

theorem binade {x : Int} (h : x ≠ 0) :
    ∃ d, Power d ∧ d ≤ mag x ∧ mag x < 2*d := by
  have aux (j : Nat) (large : mag x < 2^j) :
      ∃ d, Power d ∧ d ≤ mag x ∧ mag x < 2*d := by
    induction j with
    | zero => simp only [Int.pow_zero,mag] at large; omega
    | succ j ih =>
      by_cases u : mag x < 2^j
      · exact ih u
      exact ⟨_,⟨j,rfl⟩,by omega,by rw [Int.pow_succ] at large; omega⟩
  apply aux x.natAbs
  have := Nat.lt_pow_self (n:=x.natAbs) (by decide : 1 < 2)
  have e : ((2^x.natAbs : Nat):Int) = 2^x.natAbs := Int.natCast_pow _ _
  unfold mag; omega

theorem normalize (p : Nat) (hp : 6 ≤ p) (i : Admissible (2^p) X l Y m n)
    (nz : (X+l)*(Y+m+n) ≠ 0) :
    ∃ a b H u v w, Factor a ∧ Factor b ∧ Base (2^p) H u v w ∧
      Inputs (2^p) H u (a*X) (a*l) (b*Y) (b*m) (b*n) := by
  have non : X ≠ 0 := by
    intro e
    have t := i.first
    rw [e,Int.zero_add] at t
    have := t.exactly i.words.1
    apply nz; rw [e,← this]; simp
  obtain ⟨d,pd,ld,hd⟩ := binade non
  obtain ⟨e,pe,le,he,me⟩ : ∃ e, Power e ∧ e ≤ mag Y ∧ mag Y < 2*e ∧ 2^p*mag m < 2*e := by
    rcases i.second with ⟨z,u⟩|h
    · have nn : n = 0 := by
        rcases i.third with h|⟨w,pw,hw,_⟩
        · exact h.2
        have := pw.pos; rw [u] at hw; unfold mag at hw; omega
      apply False.elim; apply nz; simp [z,u,nn]
    exact h
  obtain ⟨R,sr,xr⟩ := direction X
  obtain ⟨S,ss,ys⟩ := direction Y
  let q : Int := 2^p
  have pow : Power q := ⟨p,rfl⟩
  let k := q*q*q
  have pk : Power k := (pow.product pow).product pow
  let a := R*(k*e)
  let b := S*(k*d)
  have pa : Factor a := by
    unfold Factor a; rw [sr.abs,mag_pos (Int.le_of_lt (pk.product pe).pos)]
    exact pk.product pe
  have pb : Factor b := by
    unfold Factor b; rw [ss.abs,mag_pos (Int.le_of_lt (pk.product pd).pos)]
    exact pk.product pd
  have s := chooseBase p hp (pd.product pe)
  have eq : base q (d*e) = k*(d*e) := by unfold base k; normInt
  have ax : a*X = k*e*mag X := by unfold a; rw [← xr]; normInt
  have by' : b*Y = k*d*mag Y := by unfold b; rw [← ys]; normInt
  have dx := (pk.product pe).pos
  have ey := (pk.product pd).pos
  refine ⟨a,b,_,_,_,_,pa,pb,s,?_,?_,?_,⟨i.words.1.dilate pa,i.words.2.1.dilate pb,
    i.words.2.2.1.dilate pb,i.words.2.2.2.dilate pb⟩,?_,i.third.dilate pb⟩
  · rw [← Int.mul_add]; exact i.first.dilate s.prec pa
  · have := Int.mul_le_mul_of_nonneg_left ld (Int.le_of_lt dx)
    have := Int.mul_lt_mul_of_pos_left hd dx
    change base q (d*e) ≤ a*X ∧ a*X < 2*base q (d*e)
    rw [eq,ax]; normInt
  · have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt ey)
    have := Int.mul_lt_mul_of_pos_left he ey
    change base q (d*e) ≤ b*Y ∧ b*Y < 2*base q (d*e)
    rw [eq,by']; normInt
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt s.prec.pos)
  rw [Int.mul_left_comm (2^p) 2,← s.ha,eq,mag_mul]
  have g : mag b = k*d := by unfold b; rw [ss.abs,mag_pos (Int.le_of_lt ey)]
  rw [g]
  have := Int.mul_lt_mul_of_pos_left me ey
  change q*(k*d*mag m) < _
  change k*d*(q*mag m) < _ at this
  normInt
end Binary
#print axioms Binary.normalize
