import Strict
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

structure Base (q H a b c : Int) : Prop where
  prec : Precision q
  ph : Power H
  pa : Power a
  pb : Power b
  pc : Power c
  ha : H = q*a
  ab : a = q*b
  bc : b = q*c

structure Inputs (q H a X l Y m n : Int) : Prop where
  first : Round q (X+l) X
  lx : H ≤ X ∧ X < 2*H
  ly : H ≤ Y ∧ Y < 2*H
  words : Word q l ∧ Word q Y ∧ Word q m ∧ Word q n
  middle : mag m < 2*a
  last : (m=0 ∧ n=0) ∨ ∃ d, Power d ∧ d ≤ mag m ∧ mag m < 2*d ∧ q*mag n < 2*d

structure Caps (H a b c X l Y m n : Int) : Prop where
  x : H ≤ X ∧ X ≤ 2*H-2*a ∧ 2*a ∣ X
  y : H ≤ Y ∧ Y ≤ 2*H-2*a ∧ 2*a ∣ Y
  low : mag l ≤ a ∧ 2*H-a ≤ 2*(X+l)
  mid : mag m ≤ 2*a-2*b
  last : mag n ≤ 2*b-2*c
  tight : b < mag n → a ≤ mag m

theorem Base.units (s : Base q H a b c) : Units q (H*H) (a*H) (b*H) (c*H) :=
  ⟨⟨s.prec,by rw [← Int.mul_assoc,← s.ab],by rw [← Int.mul_assoc,← s.bc],
      s.pb.product s.ph,s.pc.product s.ph⟩,
    by rw [← Int.mul_assoc,← s.ha],s.pa.product s.ph⟩

theorem Base.sizes (s : Base q H a b c) :
    0 < c ∧ 64*c ≤ b ∧ 64*b ≤ a ∧ 64*a ≤ H := by
  have := Int.mul_le_mul_of_nonneg_right s.prec.size (Int.le_of_lt s.pa.pos)
  have h : Scale q a b c := ⟨s.prec,s.ab,s.bc,s.pb,s.pc⟩
  have := s.ha; have := h.bounds; omega

theorem Base.squares (s : Base q H a b c) : a*a = b*H ∧ a*b = c*H ∧ b*b = a*c := by
  constructor
  · conv => lhs; lhs; rw [s.ab]
    rw [s.ha]; normInt
  constructor
  · rw [s.ha]; conv => lhs; rhs; rw [s.bc]
    normInt
  rw [s.ab]; conv => lhs; rhs; rw [s.bc]
  normInt

theorem Word.prev {d t z} (w : Word q z) (h : Precision q) (p : Power t)
    (dt : d = q*t) (small : z < 2*d) : z ≤ 2*d-2*t := by
  have := Int.mul_le_mul_of_nonneg_right h.size (Int.le_of_lt p.pos)
  have := p.pos
  by_cases e : d ≤ z
  · have dv := w.grid h p.double (by rw [Int.mul_left_comm,← dt]; unfold mag; omega)
    have g := Int.dvd_sub (show 2*t ∣ 2*d by exact ⟨q,by rw [dt,Int.mul_assoc,Int.mul_comm t]⟩) dv
    have := Int.le_of_dvd (by omega : 0 < 2*d-z) g; omega
  omega

theorem Word.abs {x} (w : Word q x) : Word q (mag x) := by
  rcases (show mag x = x ∨ mag x = -x by unfold mag; omega) with e|e
  · rw [e]; exact w
  rw [e]; exact w.neg

theorem caps (s : Base q H a b c) (i : Inputs q H a X l Y m n) : Caps H a b c X l Y m n := by
  obtain ⟨wl,wy,wm,wn⟩ := i.words
  obtain ⟨cp,bp,ap,hp⟩ := s.sizes
  have p := s.prec
  have hx := i.lx
  have hy := i.ly
  have last : mag n < 2*b ∧ (b < mag n → a ≤ mag m) := by
    rcases i.last with ⟨_,en⟩ | ⟨d,pd,dm,_,nd⟩
    · rw [en]; simp [mag]; omega
    have := i.middle
    have da : d ≤ a := by
      by_cases e : a < d
      · have := s.pa.gap pd e; omega
      omega
    have n' := Int.lt_of_mul_lt_mul_left (show q*mag n < q*(2*b) by
      rw [Int.mul_left_comm,← s.ab]; omega) (Int.le_of_lt p.pos)
    refine ⟨n',fun h => ?_⟩
    by_cases e : d < a
    · have := pd.gap s.pa e
      have := Int.mul_lt_mul_of_pos_left h p.pos
      rw [← s.ab] at this; omega
    omega
  have el := i.first.outputError p s.pa.double (by rw [Int.mul_left_comm,← s.ha]; unfold mag; omega)
  have wl' := multiple p s.pa (i:=q-1) (by have := p.size; unfold mag; omega)
  rw [Int.sub_mul,Int.one_mul,← s.ha] at wl'
  have lower := i.first.near _ wl'
  refine ⟨⟨hx.1,i.first.word.prev p s.pa s.ha hx.2,
    i.first.word.grid p s.pa.double (by rw [Int.mul_left_comm,← s.ha]; unfold mag; omega)⟩,
    ⟨hy.1,wy.prev p s.pa s.ha hy.2,
    wy.grid p s.pa.double (by rw [Int.mul_left_comm,← s.ha]; unfold mag; omega)⟩,?_,
    wm.abs.prev p s.pb s.ab i.middle,wn.abs.prev p s.pc s.bc last.1,last.2⟩
  unfold mag at el lower ⊢; omega
end Binary
#print axioms Binary.caps
