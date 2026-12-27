import Compress

namespace Binary
variable {q h x y u v m : Int} {F : Int → Int}

-- h, x, y, u, v are respectively XY, Xm, lY, lm, Xn in a common unit.
structure Cross (q x u v : Int) : Prop where
  lm : q*mag u ≤ mag x
  xn : q*mag v ≤ 2*mag x

def crossSum (F : Int → Int) (x y : Int) := F (F x + F y)
def fusedC (F : Int → Int) (x y u : Int) := F (u+(F x+F y-crossSum F x y))
def fusedD (F : Int → Int) (y v : Int) := F (v+(y-F y))
def roundedZ (F : Int → Int) (x y v : Int) := F (fusedD F y v + (x-F x))

theorem multiple (a : Precision q) (d : Power m) {i : Int} (b : mag i ≤ q) : Word q (i*m) := by
  have e := Int.mul_le_mul_of_nonneg_right b (Int.le_of_lt d.pos)
  apply Word.short a d (Int.dvd_mul_left _ _)
  unfold mag
  rw [Int.natAbs_mul,Int.natCast_mul,Int.natAbs_of_nonneg (Int.le_of_lt d.pos)]
  exact e

theorem below (a : Precision q) (r : Nearest q F) (d : Power m) {z : Int}
    (b : mag (F z) < q*m) : mag z < q*m := by
  have w := multiple a d (i:=q) (by have := a.size; simp only [mag]; omega)
  exact Int.not_le.mp (fun e => Int.not_le.mpr b ((r z).floor w e))

theorem smallCross (a : Precision q) (r : Nearest q F) (d : Power m)
    (h : ¬ m ∣ crossSum F x y) :
    mag x < q*m ∧ mag y < q*m ∧ 2*mag (F x+F y) < q*m := by
  have floor (z) (e : ¬m ∣ F z) : 2*mag z < q*m :=
    Int.not_le.mp fun b => e ((r z).word.grid a d ((r z).carry a d b))
  have s := floor (F x+F y) h
  have alt : 2*mag (F x) < q*m ∨ 2*mag (F y) < q*m := by
    by_cases e : q*m ≤ 2*mag (F x)
    · right; apply Int.not_le.mp; intro f
      exact h ((r _).grid a d (Int.dvd_add ((r x).word.grid a d e) ((r y).word.grid a d f)))
    exact .inl (by omega)
  exact ⟨below a r d (by simp only [mag] at *; omega),
    below a r d (by simp only [mag] at *; omega),s⟩

theorem fromTail (a : Precision q) (r : Nearest q F) (d : Power m)
    (b : Cross q x u v)
    (large : q*m ≤ 2*mag (F (fusedC F x y u + roundedZ F x y v)) ∨
      q*m ≤ 2*mag (fusedC F x y u)) :
    m ∣ crossSum F x y := by
  apply Classical.byContradiction
  intro no
  obtain ⟨xb,yb,ab⟩ := smallCross a r d no
  have u1 : mag u ≤ m := Int.le_of_mul_le_mul_left
    (Int.le_trans b.lm (Int.le_of_lt xb)) a.pos
  have v1 : mag v ≤ 2*m := Int.le_of_mul_le_mul_left (by
    rw [Int.mul_left_comm]; have := b.xn; omega) a.pos
  have mp := d.pos
  have sz := a.size
  have ax := (r x).error a d (Int.le_of_lt xb)
  have by' := (r y).error a d (Int.le_of_lt yb)
  have ab' := (r _).error a d (show mag (F x+F y) ≤ q*m by simp only [mag] at *; omega)
  have c : mag (fusedC F x y u) ≤ 2*m := by
    apply (r _).cap (multiple a d (by simp [mag]; omega))
    unfold crossSum; simp only [mag] at *; omega
  have dd : mag (fusedD F y v) ≤ 3*m := by
    apply (r _).cap (multiple a d (by simp [mag]; omega))
    simp only [mag] at *; omega
  have z : mag (roundedZ F x y v) ≤ 4*m := by
    apply (r _).cap (multiple a d (by simp [mag]; omega))
    simp only [mag] at *; omega
  have j : mag (F (fusedC F x y u + roundedZ F x y v)) ≤ 6*m := by
    apply (r _).cap (multiple a d (by simp [mag]; omega))
    simp only [mag] at c z ⊢; omega
  have := Int.mul_le_mul_of_nonneg_right sz (Int.le_of_lt mp)
  omega

def sweep (F : Int → Int) (H v t C Z : Int) : Int × Int × Int × Int :=
  let j := F (C+Z)
  let k := F (t+j)
  let i := F (v+k)
  (H+i-F (H+i),v+k-i,t+j-k,C+Z-j)

def tails (F : Int → Int) (h x y u v : Int) :=
  let w := crossSum F x y
  let s := h - F h + w
  sweep F (F h) (F s) (s - F s) (fusedC F x y u) (roundedZ F x y v)

theorem propagate (a : Precision q) (r : Nearest q F) (d : Power m) (b : Cross q x u v)
    (head : m ∣ h)
    (large : q*m ≤ 2*mag (F (fusedC F x y u + roundedZ F x y v)) ∨
      q*m ≤ 2*mag (fusedC F x y u))
    (j : m ∣ F (fusedC F x y u + roundedZ F x y v)) :
    let (e₁,e₂,e₃,_) := tails F h x y u v
    Three m e₁ e₂ e₃ := by
  have step {z} (e : m ∣ z) := (r z).grid a d e
  have rem {z} (e : m ∣ z) := Int.dvd_sub e (step e)
  have s := Int.dvd_add (rem head) (fromTail a r d b large)
  have t := Int.dvd_add (rem s) j
  have i := Int.dvd_add (step s) (step t)
  exact ⟨rem (Int.dvd_add (step head) (step i)),rem i,rem t⟩
end Binary
#print axioms Binary.fromTail
#print axioms Binary.propagate
