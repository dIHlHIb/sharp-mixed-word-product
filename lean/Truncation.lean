import Grid

namespace Binary
variable {q U V W h x y u v : Int} {F : Int → Int}

def trunc (F : Int → Int) (h x y u v : Int) :=
  let (a,b,c,d) := tails F h x y u v
  (Losses.compress (sum F) a b c d).2.2

def Sized (U V W : Int) (F : Int → Int) (h x y u v : Int) :=
  let (a,b,c,d) := tails F h x y u v
  Tail U V W a b c d

structure Truncation (V W j C Z T : Int) : Prop where
  absolute : 2*mag T ≤ 3*W
  improved : V ≤ mag j → mag T ≤ W
  exact : V ≤ mag C → V ≤ mag Z → T = 0

theorem truncation (s : Scale q U V W) (r : Nearest q F) (b : Cross q x u v)
    (head : V ∣ h) (cap : mag (F (fusedC F x y u + roundedZ F x y v)) ≤ 13*V)
    (sizes : Sized U V W F h x y u v) :
    Truncation V W (F (fusedC F x y u + roundedZ F x y v))
      (fusedC F x y u) (roundedZ F x y v) (trunc F h x y u v) := by
  let C := fusedC F x y u
  let Z := roundedZ F x y v
  let j := F (C+Z)
  let e := tails F h x y u v
  have last : e.2.2.2 = C+Z-j := rfl
  obtain ⟨wp,wv,vu⟩ := s.bounds
  obtain ⟨m,p,mesh,err,magj⟩ := (r (C+Z)).residual s.prec
  have common : Three m e.1 e.2.1 e.2.2.1 := by
    rcases magj with one|large
    · subst m
      exact ⟨⟨_,(Int.one_mul _).symm⟩,⟨_,(Int.one_mul _).symm⟩,⟨_,(Int.one_mul _).symm⟩⟩
    have le : m ≤ V := Int.le_of_mul_le_mul_left (by
      have := Int.mul_le_mul_of_nonneg_right s.prec.size (Int.le_of_lt s.pv.pos)
      unfold C Z at large
      have := s.pv.pos; omega) s.prec.pos
    exact propagate s.prec r p b (Int.dvd_trans (p.chain s.pv le) head) (.inl large) mesh
  have bound := discard (a:=e.1) (b:=e.2.1) (c:=e.2.2.1) (d:=e.2.2.2) s r sizes
    ⟨m,p,common,err⟩
  have h2 := Int.dvd_trans (s.pw.double.chain s.pv (by omega)) head
  have eq : q*(2*W) = 2*V := by rw [Int.mul_left_comm,← s.vw]
  refine ⟨bound.limit,fun hj => bound.improved ?_,fun hc hz => ?_⟩
  · have a : q*(2*W) ≤ 2*mag j := by rw [eq]; exact Int.mul_le_mul_of_nonneg_left hj (by decide)
    exact propagate s.prec r s.pw.double b h2 (.inl a)
      ((r (C+Z)).word.grid s.prec s.pw.double a)
  have a : q*(2*W) ≤ 2*mag C := by rw [eq]; exact Int.mul_le_mul_of_nonneg_left hc (by decide)
  have z : q*(2*W) ≤ 2*mag Z := by rw [eq]; exact Int.mul_le_mul_of_nonneg_left hz (by decide)
  have wc : Word q C := (r _).word
  have wz : Word q Z := (r _).word
  have m1 := Int.dvd_add (wc.grid s.prec s.pw.double a) (wz.grid s.prec s.pw.double z)
  have m2 := (r _).grid s.prec s.pw.double m1
  exact bound.zero (propagate s.prec r s.pw.double b h2 (.inr a) m2) (Int.dvd_sub m1 m2)

theorem truncExample (q : Int) (a : Precision q) (d : Power q) :
    ∃ F, Nearest q F ∧ trunc F 0 0 0 0 0 = 0 := by
  obtain ⟨F,r⟩ := existsNearest a
  have z := (r 0).exactly (Word.zero a)
  refine ⟨F,r,?_⟩
  have s : Scale q (q*q) q 1 := ⟨a,rfl,by simp,d,.one⟩
  have sz := a.size
  have t := truncation (h:=0) (x:=0) (y:=0) (u:=0) (v:=0) s r
    (by constructor <;> simp [mag]) ⟨0,by simp⟩
    (by simp [fusedC,roundedZ,crossSum,fusedD,z,mag]; omega)
    (by simp [Sized,tails,sweep,crossSum,fusedC,fusedD,roundedZ,z]
        have := Int.mul_pos a.pos a.pos
        constructor <;> simp [mag] <;> omega)
  simp [trunc,tails,sweep,Losses.compress,sum,crossSum,fusedC,fusedD,roundedZ,z]
end Binary
#print axioms Binary.truncation
#print axioms Binary.truncExample
