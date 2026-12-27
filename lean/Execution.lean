import Denominator
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}

def product (F : Int → Int) (X l Y m n : Int) :=
  result F (X*Y) (X*m) (l*Y) (l*m) (X*n)

def LocalCase (q H c X l Y m n : Int) (F : Int → Int) :=
  2*(X*Y) < 3*(H*H) → Hard q (H*H) (c*H) ((X+l)*(Y+m+n)) (mag (l*n))
    (err F (preC F (X*m) (l*Y) (l*m))) (err F (preD F (l*Y) (X*n)))
    (err F (preZ F (X*m) (l*Y) (X*n)))

def Bound (q t X l Y m n : Int) (F : Int → Int) :=
  let P := (X+l)*(Y+m+n)
  q*(q*q*q*mag (P-product F X l Y m n)) < (10*q-t)*P

theorem execution {t} (s : Base q H a b c) (f : Upper.Format q t) (r : Nearest q F)
    (i : Inputs q H a X l Y m n) (d : LocalCase q H c X l Y m n F) :
    Bound q t X l Y m n F :=
  strict s.units r (products s r i) f (denominator s i) d

def base (q c : Int) := q*(q*(q*c))
theorem chooseBase (p : Nat) (hp : 6 ≤ p) (d : Power c) :
    Base (2^p) (base (2^p) c) (2^p*(2^p*c)) (2^p*c) c := by
  obtain ⟨t,f⟩ := Upper.format p hp
  have e : Power (2^p) := ⟨p,rfl⟩
  have a := e.product (e.product d)
  exact ⟨⟨f.size,by have := f.mod4; omega⟩,e.product a,a,e.product d,d,rfl,rfl,rfl⟩

theorem exampleExecution {t} (s : Base q H a b c) (f : Upper.Format q t) :
    ∃ F t, Nearest q F ∧ Upper.Format q t ∧ Inputs q H a H 0 H 0 0 ∧
      LocalCase q H c H 0 H 0 0 F ∧ Bound q t H 0 H 0 0 F := by
  obtain ⟨F,r⟩ := existsNearest s.prec
  have w : Word q H := by rw [s.ha]; exact multiple s.prec s.pa (by have := s.prec.size; unfold mag; omega)
  have z := Word.zero s.prec
  have := s.sizes
  have i : Inputs q H a H 0 H 0 0 :=
    ⟨⟨w,by intros; unfold mag; omega⟩,by omega,by omega,⟨z,w,z,z⟩,by unfold mag; omega,.inl ⟨rfl,rfl⟩⟩
  have d : LocalCase q H c H 0 H 0 0 F := by
    intro _ e
    have := Int.mul_pos s.pc.pos s.ph.pos
    simp [mag] at e; omega
  exact ⟨F,t,r,f,i,d,execution s f r i d⟩
end Binary
#print axioms Binary.execution
#print axioms Binary.exampleExecution
