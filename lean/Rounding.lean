import Binary
namespace Binary
variable {q x y d : Int}

-- A grid cell, including a carry into the next binade.
theorem Round.error (r : Round q x y) (a : Precision q) (h : Power d)
    (b : mag x ≤ q*d) : 2*mag (x-y) ≤ d := by
  have dp := h.pos
  have non := Int.emod_nonneg x (Int.ne_of_gt dp)
  have lt := Int.emod_lt_of_pos x dp
  have e := Int.ediv_add_emod x d
  let k := x / d
  have lower : -q ≤ k := by
    apply Int.not_lt.mp
    intro u
    have t := Int.mul_le_mul_of_nonneg_left (show k ≤ -q-1 by omega) (Int.le_of_lt dp)
    rw [Int.mul_sub,Int.mul_neg,Int.mul_one,Int.mul_comm d q] at t
    unfold k at t; simp only [mag] at b; omega
  by_cases z : x%d = 0
  · have w := r.exactly (Word.short a h ⟨k,by unfold k; omega⟩ b)
    simp only [mag]; omega
  have upper : k+1 ≤ q := by
    apply Int.not_lt.mp
    intro u
    have t := Int.mul_le_mul_of_nonneg_left (show q ≤ k by omega) (Int.le_of_lt dp)
    rw [Int.mul_comm d q] at t
    unfold k at t; simp only [mag] at b; omega
  have W (i : Int) (l : -q ≤ i) (u : i ≤ q) : Word q (d*i) := by
    apply Word.short a h (Int.dvd_mul_right _ _)
    have u' := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt dp)
    have l' := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt dp)
    rw [Int.mul_neg] at l'
    rw [Int.mul_comm q d]
    simp only [mag]; omega
  have u := r.near _ (W k lower (by omega))
  have v := r.near _ (W (k+1) (by omega) upper)
  rw [Int.mul_add,Int.mul_one] at v
  unfold k at u v
  simp only [mag] at *
  omega

theorem Round.outputError (r : Round q x y) (a : Precision q) (h : Power d)
    (b : mag y < q*d) : 2*mag (x-y) ≤ d := by
  apply r.error a h
  have w : Word q (q*d) := Word.short a h (Int.dvd_mul_left _ _)
    (by have := Int.mul_pos a.pos h.pos; simp only [mag]; omega)
  exact Int.not_lt.mp fun e => Int.not_le.mpr b (r.floor w (Int.le_of_lt e))

theorem mesh (a : Precision q) (x : Int) :
    ∃ d, Power d ∧ mag x < q*d ∧ (d = 1 ∨ q*d ≤ 2*mag x) := by
  have size := a.size
  have aux (j : Nat) (large : mag x < q*2^j) :
      ∃ d, Power d ∧ mag x < q*d ∧ (d = 1 ∨ q*d ≤ 2*mag x) := by
    induction j with
    | zero => exact ⟨_,⟨0,rfl⟩,large,.inl rfl⟩
    | succ j ih =>
      by_cases b : mag x < q*2^j
      · exact ih b
      exact ⟨_,⟨j+1,rfl⟩,large,.inr (by rw [Int.pow_succ,← Int.mul_assoc]; omega)⟩
  apply aux x.natAbs
  have p := Nat.lt_pow_self (n:=x.natAbs) (by decide : 1 < 2)
  have e : ((2^x.natAbs : Nat) : Int) = 2^x.natAbs := Int.natCast_pow _ _
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
    (show 0 ≤ (2:Int)^x.natAbs by omega)
  unfold mag; omega

theorem Round.residual (r : Round q x y) (a : Precision q) :
    ∃ d, Power d ∧ d ∣ y ∧ 2*mag (x-y) ≤ d ∧
      (d = 1 ∨ q*d ≤ 2*mag y) := by
  obtain ⟨m,h,u,v⟩ := mesh a y
  refine ⟨m,h,?_,r.outputError a h u,v⟩
  rcases v with rfl|v
  · exact ⟨y,by simp⟩
  exact r.word.grid a h v

theorem existsNearest (a : Precision q) : ∃ F, Nearest q F := by
  classical
  have atPoint (x : Int) (n : Nat) (y : Int) (hy : Word q y)
      (bound : (x-y).natAbs ≤ n) : ∃ z, Round q x z := by
    induction n generalizing y with
    | zero =>
      exact ⟨y,hy,by intros; simp only [mag]; omega⟩
    | succ n ih =>
      by_cases e : ∃ z, Word q z ∧ (x-z).natAbs ≤ n
      · obtain ⟨z,h,b⟩ := e; exact ih z h b
      exact ⟨y,hy,fun z hz => by
        have u : ¬(x-z).natAbs ≤ n := fun t => e ⟨z,hz,t⟩
        simp only [mag]; omega⟩
  have h (x) := atPoint x _ _ (Word.zero a) (Nat.le_refl _)
  exact ⟨fun x => Classical.choose (h x),fun x => Classical.choose_spec (h x)⟩

end Binary
#print axioms Binary.Round.error
#print axioms Binary.Round.residual
#print axioms Binary.existsNearest
