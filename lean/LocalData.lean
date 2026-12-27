import Addition
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem localData (s : Base q H a b c) (r : Nearest q F) (i : Inputs q H a X l Y m n) :
    LocalCase q H c X l Y m n F := by
  intro sm ln bigC bigD bigZ
  have xx : H < X := by
    apply Int.not_le.mp
    intro le
    have e : X = H := by have := i.lx; omega
    have f := (r (X*m)).exactly (by rw [e,Int.mul_comm]; exact i.words.2.2.1.scale s.ph)
    have g := (r (fusedD F (l*Y) (X*n))).exactly ((r _).word)
    simp only [err,preZ,f,Int.sub_self,Int.add_zero,g,mag,Int.natAbs_zero,Int.natCast_zero] at bigZ
    have := Int.mul_pos s.pc.pos s.ph.pos; omega
  obtain ⟨I,J,K,M,N,o,ix,jy,lk,mm,nn⟩ := offsets s i xx ln
  obtain ⟨L,sl,el⟩ := direction l
  obtain ⟨R,sr,em⟩ := direction m
  obtain ⟨S,ss,en⟩ := direction n
  obtain ⟨A,B,t,z,d⟩ := twoWords s r i o ix jy lk mm sl sr el em
  have p := s.units.toScale
  have cm : q*(L*R*(l*m)) = (q-K)*M*(c*H) := by
    have base : q*(b*b) = c*H := by
      rw [← Int.mul_assoc,← s.ab,s.squares.2.1]
    rw [← base,show L*R*(l*m) = L*l*(R*m) by normInt,el,em,lk,mm]
    normInt
  have xn : q*(S*(X*n)) = (q+I)*N*(c*H) := by
    rw [Int.mul_left_comm S, en,nn,ix,s.ha]; normInt
  obtain ⟨smallC,smallD⟩ := (forward s.units r (products s r i)).2.2.2.2.2 sm
  obtain ⟨g,eg,diff⟩ := difference p r d S
  obtain ⟨e,size,mesh,lo,hi,ce⟩ := fusion p r d eg cm bigC smallC
  obtain ⟨D,dr,zs⟩ := addition p r d o ss xn bigD smallD bigZ
  refine ⟨I,J,K,M,N,A,B,t,z,D,S*L,S*R,g,e,?_,lowDenom s (caps s i) ix jy,
    omitted s (caps s i) (by omega),ce⟩
  refine ⟨o.high,o.lows,⟨ss.mul sl,ss.mul sr⟩,d.first.prod,?_,d.first.large,
    d.second.prod,⟨d.second.low,d.upper,d.rem⟩,d.second.even,d.second.half,
    diff,size,mesh,⟨lo,hi⟩,dr,zs⟩
  intro small
  have z1 := Int.mul_le_mul (show q ≤ q+I by have := o.high; omega) (show q ≤ M by have := o.lows; omega)
    (Int.le_of_lt s.prec.pos) (by have := o.high; have := s.prec.pos; omega)
  have a1 : q ≤ A := by
    by_cases h : q ≤ A
    · exact h
    have b1 := Int.mul_le_mul_of_nonneg_left (show A ≤ q-1 by omega) (Int.le_of_lt s.prec.pos)
    have := d.first.half (.inl (by omega)); have := d.first.prod
    have := s.prec.size; normInt
  exact ⟨d.first.even a1,d.first.small small⟩
end Binary
#print axioms Binary.localData
