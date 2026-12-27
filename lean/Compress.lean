import Rounding
import Losses
namespace Binary

variable {q U V W a b c d : Int} {F : Int → Int}

def sum (F : Int → Int) (x y : Int) := (F (x+y), x+y-F (x+y))
theorem exactSum (F) : Losses.Exact (sum F) := by
  intro x y; simp [sum]; omega

structure Scale (q U V W : Int) : Prop where
  prec : Precision q
  uv : U = q*V
  vw : V = q*W
  pv : Power V
  pw : Power W

structure Tail (U V W a b c d : Int) : Prop where
  first : mag a ≤ U
  second : mag b ≤ 8*V
  third : mag c ≤ 16*W
  fourth : mag d ≤ 8*W

def Three (m a b c : Int) := m ∣ a ∧ m ∣ b ∧ m ∣ c

-- Either one rounding residual is lost, or a nonzero second
-- residual and the last input are lost together.
def Suffix (W a b c d T : Int) :=
  (mag T ≤ W ∧ ∀ m, Power m → Three m a b c → m ∣ d → m ∣ T) ∨
  (∃ f, mag f ≤ W ∧ f ≠ 0 ∧ T = f+d ∧ ∀ m, Power m → Three m a b c → m ∣ f)

theorem Scale.bounds (s : Scale q U V W) : 0 < W ∧ 64*W ≤ V ∧ 64*V ≤ U := by
  have wp := s.pw.pos
  have vp := s.pv.pos
  have := Int.mul_le_mul_of_nonneg_right s.prec.size (Int.le_of_lt wp)
  have := Int.mul_le_mul_of_nonneg_right s.prec.size (Int.le_of_lt vp)
  have := s.uv; have := s.vw; omega

theorem small (s : Scale q U V W) (r : Nearest q F) {x : Int} (b : mag x ≤ 2*V) :
    mag (x-F x) ≤ W := by
  have := (r x).error s.prec s.pw.double (by rw [Int.mul_left_comm,← s.vw]; exact b)
  omega

theorem compress (s : Scale q U V W) (r : Nearest q F) (h : Tail U V W a b c d) :
    Suffix W a b c d (Losses.compress (sum F) a b c d).2.2 := by
  obtain ⟨sa,sb,sc,sd⟩ := h
  obtain ⟨wp,vp,up⟩ := s.bounds
  have first (x) (hx : mag x ≤ 2*U) : mag (x-F x) ≤ V := by
    have := (r x).error s.prec s.pv.double (by rw [Int.mul_left_comm,← s.uv]; exact hx)
    omega
  have head := first (a+b) (by simp only [mag] at *; omega)
  have both (x) (hx : mag x ≤ V) :
      mag (x+c-F (x+c)) ≤ W :=
    small s r (by simp only [mag] at *; omega)
  have grid (m) (hm : Power m) {x} (hx : m ∣ x) : m ∣ F x := (r _).grid s.prec hm hx
  have rem (m) (hm : Power m) {x} (hx : m ∣ x) : m ∣ x-F x := Int.dvd_sub hx (grid m hm hx)
  have single {x} (hx : mag x ≤ V+16*W)
      (u : ∀ m, Power m → Three m a b c → m ∣ x) :
      Suffix W a b c d (x+d-F (x+d)) :=
    .inl ⟨small s r (by simp only [mag] at *; omega),
      fun m hm z e => rem m hm (Int.dvd_add (u m hm z) e)⟩
  simp only [Losses.compress,sum]
  split
  next e =>
    have f := first (F (a+b)+c) (by simp only [mag] at *; omega)
    split
    · exact .inl ⟨by simp [mag]; omega,fun m _ _ _ => ⟨0,by simp⟩⟩
    apply single (by omega)
    rintro m hm ⟨u,v,w⟩
    exact rem _ hm (Int.dvd_add (grid _ hm (Int.dvd_add u v)) w)
  have f := both _ head
  split
  next e =>
    apply single (by simp only [mag] at *; omega)
    rintro m hm ⟨u,v,w⟩
    exact grid _ hm (Int.dvd_add (rem _ hm (Int.dvd_add u v)) w)
  next ne =>
    refine .inr ⟨_,f,ne,rfl,?_⟩
    rintro m hm ⟨u,v,w⟩
    exact rem _ hm (Int.dvd_add (rem _ hm (Int.dvd_add u v)) w)

structure Discard (W : Int) (a b c d T : Int) : Prop where
  limit : 2*mag T ≤ 3*W
  improved : Three (2*W) a b c → mag T ≤ W
  zero : Three (2*W) a b c → 2*W ∣ d → T = 0

theorem discard (s : Scale q U V W) (r : Nearest q F) (h : Tail U V W a b c d)
    (common : ∃ m, Power m ∧ Three m a b c ∧ 2*mag d ≤ m) :
    Discard W a b c d (Losses.compress (sum F) a b c d).2.2 := by
  have t := compress s r h
  generalize Losses.compress (sum F) a b c d = v at t ⊢
  obtain ⟨wp,_,_⟩ := s.bounds
  rcases t with ⟨bnd,g⟩|⟨f,bnd,nz,eq,g⟩
  · exact ⟨by omega,fun _ => bnd,fun a b => Losses.grid_zero (by omega)
      (by simp only [mag] at bnd; omega) (g _ s.pw.double a b)⟩
  have bad : ¬Three (2*W) a b c := fun a => nz (Losses.grid_zero (by omega)
    (by simp only [mag] at bnd; omega) (g _ s.pw.double a))
  obtain ⟨m,hm,grid,le⟩ := common
  have u := g _ hm grid
  have lim : m ≤ mag f := by
    apply Int.not_lt.mp
    intro a
    exact nz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs u (by simp only [mag] at a; omega))
  exact ⟨by simp only [mag] at *; omega,fun e => (bad e).elim,fun e => (bad e).elim⟩
end Binary
#print axioms Binary.compress
#print axioms Binary.discard
