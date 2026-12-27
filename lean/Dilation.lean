import Normalized
namespace Binary
variable {q k x y z : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))
theorem unscale (a : Precision q) (p : Power k) (w : Word q (k*x)) : Word q x := by
  have kp := p.pos
  obtain ⟨d,t,⟨j,e⟩,h⟩ := w
  rw [mag_mul,mag_pos (Int.le_of_lt kp)] at h
  by_cases le : d ≤ k
  · have := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt a.pos)
    have : mag x < q := Int.lt_of_mul_lt_mul_left (a:=k) (by normInt) (Int.le_of_lt kp)
    exact ⟨1,.one,⟨x,by simp⟩,by omega⟩
  obtain ⟨m,pm,hm⟩ : ∃ m, Power m ∧ d = k*m := by
    obtain ⟨u,pu⟩ := p
    obtain ⟨v,pv⟩ := t
    have uv : u ≤ v := by
      apply Nat.le_of_not_lt; intro b
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt b)
      have conv (i : Nat) : ((2^i : Nat):Int) = 2^i := Int.natCast_pow _ _
      rw [← conv] at pu pv; omega
    refine ⟨2^(v-u),⟨_,rfl⟩,?_⟩
    have add (n : Nat) : (2:Int)^(u+n) = 2^u*2^n := by
      induction n with
      | zero => simp
      | succ n ih => rw [← Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ _ n,Int.mul_assoc]
    rw [pu,pv,← add,Nat.add_sub_of_le uv]
  rw [hm,Int.mul_assoc] at e
  rw [hm,Int.mul_left_comm] at h
  exact ⟨m,pm,⟨j,Int.eq_of_mul_eq_mul_left (Int.ne_of_gt kp) e⟩,
    Int.lt_of_mul_lt_mul_left h (Int.le_of_lt kp)⟩

theorem Round.scale (r : Round q x y) (a : Precision q) (p : Power k) :
    Round q (k*x) (k*y) := by
  have kp := p.pos
  obtain ⟨G,g⟩ := existsNearest a
  obtain ⟨i,e⟩ := (g (k*x)).grid a p (Int.dvd_mul_right _ _)
  have w := (g (k*x)).word
  rw [e] at w
  refine ⟨by rw [Int.mul_comm]; exact r.word.scale p,fun z wz => ?_⟩
  have h := (g (k*x)).near _ wz
  rw [e,← Int.mul_sub,mag_mul] at h
  rw [← Int.mul_sub,mag_mul]
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (r.near _ (unscale a p w)) (nonneg _)) h

def Factor (k : Int) := Power (mag k)

theorem Factor.nz (t : Factor k) : k ≠ 0 := by
  have := Power.pos t; unfold mag at this; omega

theorem Factor.mul (p : Factor x) (t : Factor y) : Factor (x*y) := by
  unfold Factor; rw [mag_mul]; exact Power.product p t

theorem Word.dilate (w : Word q x) (t : Factor k) : Word q (k*x) := by
  have a := w.scale (show Power (mag k) from t)
  rw [Int.mul_comm] at a
  rcases (show k = mag k ∨ k = -(mag k) by unfold mag; omega) with e|e
  · rw [e]; exact a
  rw [e,Int.neg_mul]; exact a.neg

theorem Round.dilate (r : Round q x y) (a : Precision q) (t : Factor k) :
    Round q (k*x) (k*y) := by
  have u := r.scale a (show Power (mag k) from t)
  obtain ⟨d,s,e⟩ := direction k
  have b := u.orient s
  rw [← Int.mul_assoc,← Int.mul_assoc,← e,s.inv] at b
  exact b

theorem extend (a : Precision q) (r : Nearest q F) (p : Factor k) :
    ∃ G, Nearest q G ∧ ∀ z, G (k*z) = k*F z := by
  classical
  let G (u) := if h : k ∣ u then k*F (Classical.choose h) else F u
  have eq (z) : G (k*z) = k*F z := by
    have h : k ∣ k*z := Int.dvd_mul_right _ _
    have e : z = Classical.choose h := Int.eq_of_mul_eq_mul_left p.nz (Classical.choose_spec h)
    unfold G; rw [dif_pos h,← e]
  refine ⟨G,fun z => ?_,eq⟩
  by_cases d : k ∣ z
  · obtain ⟨u,rfl⟩ := d
    rw [eq]; exact (r u).dilate a p
  unfold G; rw [dif_neg d]; exact r z
end Binary
#print axioms Binary.extend
