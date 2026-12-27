import Std
namespace Binary

abbrev mag (x : Int) : Int := x.natAbs
def Power (d : Int) := ∃ j : Nat, d = 2^j

structure Precision (q : Int) : Prop where
  size : 64 ≤ q
  even : q % 2 = 0

-- On an integer grid, a nonzero word is a signed significand of
-- magnitude less than q times a power of two. Zero is included.
def Word (q z : Int) := ∃ d, Power d ∧ d ∣ z ∧ mag z < q*d

-- All nearest ties are permitted. In particular the result applies
-- to the even choice without requiring a particular tie resolution.
structure Round (q x y : Int) : Prop where
  word : Word q y
  near : ∀ z, Word q z → mag (x-y) ≤ mag (x-z)

def Nearest (q : Int) (F : Int → Int) := ∀ x, Round q x (F x)

variable {q x y d m : Int}
theorem Power.pos (h : Power d) : 0 < d := by
  obtain ⟨j,rfl⟩ := h
  exact Int.pow_pos (by decide)

theorem Power.one : Power 1 := ⟨0,rfl⟩

theorem Power.double (h : Power d) : Power (2*d) := by
  obtain ⟨j,rfl⟩ := h
  exact ⟨j+1,by rw [Int.pow_succ,Int.mul_comm]⟩

theorem Power.product (h : Power d) (u : Power m) : Power (d*m) := by
  obtain ⟨i,rfl⟩ := u
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Int.pow_succ,← Int.mul_assoc,Int.mul_comm]; exact ih.double

theorem Power.chain (h : Power d) (u : Power m) (le : d ≤ m) : d ∣ m := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := u
  have ix : i ≤ j := by
      apply Nat.le_of_not_lt
      intro a
      have b := Nat.pow_le_pow_right (by decide : 0 < 2) a
      rw [Nat.pow_succ] at b
      have conv (k : Nat) : ((2^k : Nat):Int) = 2^k := Int.natCast_pow _ _
      rw [← conv,← conv] at le
      have := Nat.pow_pos (a:=2) (n:=j) (by decide)
      omega
  induction ix with
  | refl => exact ⟨1,by simp⟩
  | @step k e ih =>
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) e
    have a : (2:Int)^i ≤ 2^k := by
      have conv (k : Nat) : ((2^k : Nat):Int) = 2^k := Int.natCast_pow _ _
      rw [← conv,← conv]; omega
    obtain ⟨w,v⟩ := ih a
    exact ⟨w*2,by rw [Int.pow_succ,v,Int.mul_assoc]⟩

theorem Power.gap (h : Power d) (u : Power m) (lt : d < m) : 2*d ≤ m := by
  obtain ⟨w,e⟩ := h.chain u (by omega)
  have h0 := h.pos
  have a := Int.lt_of_mul_lt_mul_left (show d*1 < d*w by omega) (Int.le_of_lt h0)
  have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ w by omega) (Int.le_of_lt h0)
  omega

theorem Precision.pos (a : Precision q) : 0 < q := by have := a.size; omega

local macro "lin" : tactic => `(tactic| (try simp only [mag] at *; all_goals omega))

theorem Word.neg (h : Word q x) : Word q (-x) := by
  obtain ⟨d,a,b,c⟩ := h
  exact ⟨d,a,Int.dvd_neg.mpr b,by lin⟩

theorem Word.zero (a : Precision q) : Word q 0 :=
  ⟨1,.one,⟨0,by simp⟩,by have := a.size; lin⟩

theorem Word.short (a : Precision q) (h : Power d) (grid : d ∣ x) (b : mag x ≤ q*d) :
    Word q x := by
  by_cases u : mag x < q*d
  · exact ⟨d,h,grid,u⟩
  have e : 2*d ∣ q*d := by
    refine ⟨q/2,?_⟩
    rw [Int.mul_right_comm,show 2*(q/2) = q by have := a.even; lin]
  refine ⟨2*d,h.double,?_,?_⟩
  · rcases (show x = q*d ∨ x = -(q*d) by lin) with v|v
    · rwa [v]
    rw [v]; exact Int.dvd_neg.mpr e
  rw [Int.mul_left_comm]
  have := Int.mul_pos a.pos h.pos
  lin

theorem Word.grid (w : Word q x) (a : Precision q) (h : Power d) (b : q*d ≤ 2*mag x) :
    d ∣ x := by
  obtain ⟨m,u,t,e⟩ := w
  by_cases r : d ≤ m
  · exact Int.dvd_trans (h.chain u r) t
  have := Int.mul_le_mul_of_nonneg_left (u.gap h (by lin)) (Int.le_of_lt a.pos)
  rw [Int.mul_left_comm] at this
  lin

theorem Round.exactly (r : Round q x y) (a : Word q x) : y = x := by
  have := r.near _ a; lin

theorem Round.cap (r : Round q x y) (w : Word q m) (b : mag x ≤ m) : mag y ≤ m := by
  have := r.near m w; have := r.near (-m) w.neg
  lin

theorem Round.floor (r : Round q x y) (w : Word q m) (b : m ≤ mag x) : m ≤ mag y := by
  have := r.near m w; have := r.near (-m) w.neg
  lin

theorem Round.carry (r : Round q x y) (a : Precision q) (h : Power d)
    (b : q*d ≤ 2*mag x) : q*d ≤ 2*mag y := by
  have e : 2*(q/2*d) = q*d := by
    rw [← Int.mul_assoc,show 2*(q/2) = q by have := a.even; lin]
  have w : Word q (q/2*d) :=
    Word.short a h (Int.dvd_mul_left _ _) (by have := Int.mul_pos a.pos h.pos; lin)
  have := r.floor w (by lin)
  lin

theorem Round.grid (r : Round q x y) (a : Precision q) (h : Power d)
    (b : d ∣ x) : d ∣ y := by
  by_cases u : mag x ≤ q*d
  · rwa [r.exactly (Word.short a h b u)]
  exact r.word.grid a h (r.carry a h (by lin))
end Binary
#print axioms Binary.Round.grid
