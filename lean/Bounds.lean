import Truncation
namespace Binary
variable {q A U V W h x y u v o P : Int} {F : Int → Int}

theorem tri (a b : Int) : mag (a+b) ≤ mag a + mag b := by unfold mag; omega
theorem nonneg (a : Int) : 0 ≤ mag a := by unfold mag; omega
theorem mag_mul (a b : Int) : mag (a*b) = mag a*mag b := by
  simp only [mag, Int.natAbs_mul, Int.natCast_mul]

theorem Power.four {d} (p : Power d) : Power (4*d) := by
  rw [show 4*d = 2*(2*d) by omega]; exact p.double.double
theorem Power.eight {d} (p : Power d) : Power (8*d) := by
  rw [show 8*d = 2*(4*d) by omega]; exact p.four.double
theorem Power.mult {d i} (p : Power d) (a : Precision q) (e : 0 ≤ i) (b : i ≤ 64) :
    Word q (i*d) := multiple a p (by have := a.size; simp only [mag]; omega)

structure Units (q A U V W : Int)  : Prop extends Scale q U V W where
  au : A = q*U
  pu : Power U

theorem Units.double (s : Units q A U V W) : Scale q (2*U) (2*V) (2*W) :=
  ⟨s.prec,by rw [Int.mul_left_comm q,← s.uv],by rw [Int.mul_left_comm q,← s.vw],
    s.pv.double,s.pw.double⟩

theorem Units.big (s : Units q A U V W) : 64*U ≤ A := by
  rw [s.au]; exact Int.mul_le_mul_of_nonneg_right s.prec.size (Int.le_of_lt s.pu.pos)

def preC (F : Int → Int) (x y u : Int) := u+(F x+F y-crossSum F x y)
def preD (F : Int → Int) (y v : Int) := v+(y-F y)
def preZ (F : Int → Int) (x y v : Int) := fusedD F y v + (x-F x)
def err (F : Int → Int) (a : Int) := mag (a-F a)

structure Front (q A U V W h x y u v o P : Int) (F : Int → Int) : Prop where
  lead : A ≤ h ∧ h ≤ 4*A ∧ 2*V ∣ h
  sizes : mag x ≤ 4*U ∧ mag y ≤ 2*U ∧ mag u ≤ 2*V ∧ mag v ≤ 4*V ∧ mag o ≤ 2*W
  tighter : 2*h < 3*A → mag (F x)+mag (F y) ≤ 4*U ∧ mag v ≤ 3*V
  cross : Cross q x u v
  exact : P = h+x+y+u+v+o
  cap : 0 < P ∧ P ≤ 4*A-2*U

structure Costs (W : Int) (F : Int → Int) (x y u v : Int) : Prop where
  c : err F (preC F x y u) ≤ 4*W
  d : err F (preD F y v) ≤ 4*W
  z : err F (preZ F x y v) ≤ 4*W

theorem forward (s : Units q A U V W) (r : Nearest q F) (b : Front q A U V W h x y u v o P F) :
    mag (h-F h) ≤ 2*U ∧ mag (crossSum F x y) ≤ 6*U ∧
    mag (fusedC F x y u) ≤ 6*V ∧ mag (roundedZ F x y v) ≤ 7*V ∧
    Costs W F x y u v ∧
    (2*h < 3*A → err F (preC F x y u) ≤ 2*W ∧ err F (preD F y v) ≤ 2*W) := by
  obtain ⟨hx,hy,hu,hv,_⟩ := b.sizes
  have a := s.prec
  have h0 := b.lead
  have := s.big
  have := s.pu.pos
  have := s.pv.pos
  have hh := (r h).error a s.pu.four (by rw [Int.mul_left_comm,← s.au]; simp only [mag]; omega)
  have ea := (r x).error a s.pv.four (by rw [Int.mul_left_comm,← s.uv]; exact hx)
  have eb := (r y).error a s.pv.double (by rw [Int.mul_left_comm,← s.uv]; exact hy)
  have fa := (r x).cap (s.pu.mult a (by decide) (by decide)) hx
  have fb := (r y).cap (s.pu.mult a (by decide) (by decide)) hy
  have ab : mag (F x+F y) ≤ 6*U := by have := tri (F x) (F y); omega
  have w := (r _).cap (s.pu.mult a (by decide) (by decide)) ab
  have ed := (r (F x+F y)).error a s.pv.eight (by rw [Int.mul_left_comm,← s.uv]; omega)
  have pc : mag (preC F x y u) ≤ 6*V := by
    unfold preC crossSum; have := tri u (F x+F y-F (F x+F y)); omega
  have pd : mag (preD F y v) ≤ 5*V := by unfold preD; have := tri v (y-F y); omega
  have d := (r _).cap (s.pv.mult a (by decide) (by decide)) pd
  have pz : mag (preZ F x y v) ≤ 7*V := by
    change mag (F (preD F y v)+(x-F x)) ≤ _
    have := tri (F (preD F y v)) (x-F x); omega
  have loss (t) (ht : mag t ≤ 8*V) : err F t ≤ 4*W := by
    have := (r t).error a s.pw.eight (by rw [Int.mul_left_comm,← s.vw]; exact ht)
    unfold err; omega
  refine ⟨by omega,w,(r _).cap (s.pv.mult a (by decide) (by decide)) pc,
    (r _).cap (s.pv.mult a (by decide) (by decide)) pz,
    ⟨loss _ (by omega),loss _ (by omega),loss _ (by omega)⟩,?_⟩
  intro sm
  obtain ⟨hs,vs⟩ := b.tighter sm
  have ds := (r (F x+F y)).error a s.pv.four (by
    rw [Int.mul_left_comm,← s.uv]; exact Int.le_trans (tri _ _) hs)
  constructor
  · apply small s.double r
    unfold preC crossSum; have := tri u (F x+F y-F (F x+F y)); omega
  apply small s.double r
  unfold preD; have := tri v (y-F y); omega
end Binary
#print axioms Binary.forward
