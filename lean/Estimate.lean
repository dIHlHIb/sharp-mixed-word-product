import Reverse
import Upper
namespace Binary
variable {q A U V W h x y u v o P : Int} {F : Int → Int}

def result (F : Int → Int) (h x y u v : Int) :=
  let S := h-F h+crossSum F x y
  (Losses.reverseSum (sum F) (F h) (F S) (S-F S) (fusedC F x y u) (roundedZ F x y v)).1

theorem balance (b : Front q A U V W h x y u v o P F) :
    mag (P-result F h x y u v) ≤ mag o + err F (preC F x y u) +
      err F (preD F y v) + err F (preZ F x y v) + mag (trunc F h x y u v) := by
  let S := h-F h+crossSum F x y
  have a : result F h x y u v + trunc F h x y u v =
      F h+F S+(S-F S)+fusedC F x y u+roundedZ F x y v :=
    Losses.reverse_exact _ (exactSum F) _ _ _ _ _
  let c := preC F x y u
  let d := preD F y v
  let z := preZ F x y v
  have e : P-result F h x y u v =
      o+(c-F c)+(d-F d)+(z-F z)+trunc F h x y u v := by
    have := b.exact
    simp only [S,c,d,z,preC,preD,preZ,fusedC,fusedD,roundedZ] at a ⊢; omega
  rw [e]
  have := tri o (c-F c)
  have := tri (o+(c-F c)) (d-F d)
  have := tri (o+(c-F c)+(d-F d)) (z-F z)
  have := tri (o+(c-F c)+(d-F d)+(z-F z)) (trunc F h x y u v)
  unfold err
  unfold c d z at *; omega

structure Denom (q A W h P o : Int) : Prop where
  large : 3*A ≤ 2*h → 3*(q-1)*(q-2)*A ≤ 2*q*q*P
  small : (2*q-1)*(q-2)*A ≤ 2*q*q*P
  omitted : q*mag o ≤ (2*q-2)*W

def Hard (q A W P l c d z : Int) :=
  W < l → W < c → W < d → 2*W < z →
    ∃ I J K M N B₁ B₂ a b D σ τ g e : Int,
      Upper.Local q I J K M N B₁ B₂ a b D σ τ g e ∧
      (q+I-1)*(q+J-2)*A ≤ q*q*P ∧
      q*l ≤ (2*q-2*K)*W ∧ q*c = mag e*W

theorem truncCosts (s : Units q A U V W) (r : Nearest q F) (b : Front q A U V W h x y u v o P F) :
    let c := err F (preC F x y u)
    let z := err F (preZ F x y v)
    let T := mag (trunc F h x y u v)
    (T ≤ 3*W ∧ (T=0 ∨ c ≤ W ∨ z ≤ W)) ∧
    (2*h < 3*A → 2*T ≤ 3*W ∧ (T=0 ∨
    ((2*c ≤ W ∨ 2*z ≤ W) ∧ (T ≤ W ∨ (c ≤ 2*W ∧ z ≤ 2*W))))) := by
  obtain ⟨l,t⟩ := reverse s r b
  let C := preC F x y u
  let Z := preZ F x y v
  let T := trunc F h x y u v
  have lo : ∀ {B D}, Truncation B D (F (F C+F Z)) (F C) (F Z) T →
      mag T ≠ 0 → mag (F C) < B ∨ mag (F Z) < B := by
    intro B D tr ne
    by_cases h1 : B ≤ mag (F C)
    · right; apply Int.not_le.mp; intro h2; exact ne (by rw [tr.exact h1 h2]; rfl)
    left; omega
  have e (m) (p : Power m) (a) (ha : mag (F a) < q*m) : 2*err F a ≤ m :=
    (r _).outputError s.prec p ha
  dsimp only
  constructor
  · refine ⟨by have := l.absolute; omega,?_⟩
    by_cases n : mag T = 0
    · exact .inl n
    have f (a) (ha : mag (F a) < 2*V) : err F a ≤ W := by
      have := e _ s.pw.double a (by rw [Int.mul_left_comm,← s.vw]; exact ha); omega
    exact .inr ((lo l n).imp (f C) (f Z))
  intro sm
  have a := t sm
  refine ⟨a.absolute,?_⟩
  by_cases n : mag T = 0
  · exact .inl n
  have alt := lo a n
  have f (a) (ha : mag (F a) < V) := e _ s.pw a (by rw [← s.vw]; exact ha)
  refine .inr ⟨alt.imp (f C) (f Z),?_⟩
  by_cases hj : V ≤ mag (F (F C+F Z))
  · exact .inl (a.improved hj)
  have sum := below s.prec r s.pw (z:=F C+F Z) (by rw [← s.vw]; omega)
  rw [← s.vw] at sum
  have f' (a) (ha : mag (F a) < 4*V) : err F a ≤ 2*W := by
    have := e _ s.pw.four a (by rw [Int.mul_left_comm,← s.vw]; exact ha); omega
  right
  simp only [mag] at alt sum
  exact ⟨f' C (by unfold mag; omega),f' Z (by unfold mag; omega)⟩
end Binary
#print axioms Binary.balance
#print axioms Binary.truncCosts
