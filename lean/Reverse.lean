import Bounds
namespace Binary
variable {q A U V W h x y u v o P : Int} {F : Int → Int}

private theorem finish {H S C Z : Int} (s : Units q A U V W) (r : Nearest q F)
    (hs : mag S ≤ 8*U) (hc : mag C ≤ 6*V) (hz : mag Z ≤ 7*V)
    (pos : 0 < P) (cap : P ≤ 4*A-2*U) (tight : 2*h < 3*A → P ≤ 2*A-2*U)
    (bal : mag (P-(H+S+C+Z)) ≤ 14*W) :
    let e := sweep F H (F S) (S-F S) C Z
    mag (F (C+Z)) ≤ 13*V ∧
    Tail (2*U) (2*V) (2*W) e.1 e.2.1 e.2.2.1 e.2.2.2 ∧
    (2*h < 3*A → Tail U V W e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  have a := s.prec
  obtain ⟨wp,vp,up⟩ := s.bounds
  let t := S-F S
  let j := F (C+Z)
  let k := F (t+j)
  let i := F (F S+k)
  have st : 2*mag t ≤ 8*V := (r _).error a s.pv.eight (by rw [Int.mul_left_comm,← s.uv]; exact hs)
  have vs := (r _).cap (s.pu.mult a (by decide) (by decide)) hs
  have cz : mag (C+Z) ≤ 13*V := by have := tri C Z; omega
  have sj : mag j ≤ 13*V := (r _).cap (s.pv.mult a (by decide) (by decide)) cz
  have tj : mag (t+j) ≤ 17*V := by have := tri t j; omega
  have sk : mag k ≤ 17*V := (r _).cap (s.pv.mult a (by decide) (by decide)) tj
  have vk : mag (F S+k) ≤ 9*U := by have := tri (F S) k; omega
  have e4 : 2*mag (C+Z-j) ≤ 2*(8*W) :=
    (r _).error a s.pw.eight.double (by rw [Int.mul_left_comm,Int.mul_left_comm q,← s.vw]; omega)
  have e3 : 2*mag (t+j-k) ≤ 4*(8*W) :=
    (r _).error a (s.pw.eight.four) (by rw [Int.mul_left_comm,Int.mul_left_comm q,← s.vw]; omega)
  have e2 : 2*mag (F S+k-i) ≤ 2*(8*V) :=
    (r _).error a s.pv.eight.double (by rw [Int.mul_left_comm,Int.mul_left_comm q,← s.uv]; omega)
  have near : mag (P-(H+i)) ≤ U := by
    have : t = S-F S := rfl
    simp only [mag] at bal e4 e3 e2 ⊢
    omega
  have l := (r (H+i)).error a s.pu.four (by
    rw [Int.mul_left_comm,← s.au]; simp only [mag] at near ⊢; omega)
  refine ⟨sj,⟨by exact show mag (H+i-F (H+i)) ≤ 2*U by omega,
    show mag (F S+k-i) ≤ _ by omega,show mag (t+j-k) ≤ _ by omega,show mag (C+Z-j) ≤ _ by omega⟩,?_⟩
  intro sm
  have l' := (r (H+i)).error a s.pu.double (by
    rw [Int.mul_left_comm,← s.au]; have := tight sm; simp only [mag] at near ⊢; omega)
  exact ⟨show mag (H+i-F (H+i)) ≤ U by omega,show mag (F S+k-i) ≤ _ by omega,
    show mag (t+j-k) ≤ _ by omega,show mag (C+Z-j) ≤ _ by omega⟩

theorem reverse (s : Units q A U V W) (r : Nearest q F) (b : Front q A U V W h x y u v o P F) :
    let j := F (fusedC F x y u + roundedZ F x y v)
    Truncation (2*V) (2*W) j (fusedC F x y u) (roundedZ F x y v) (trunc F h x y u v) ∧
    (2*h < 3*A → Truncation V W j (fusedC F x y u) (roundedZ F x y v) (trunc F h x y u v)) := by
  obtain ⟨hl,hw,hc,hz,⟨cc,cd,cz⟩,_⟩ := forward s r b
  obtain ⟨hx,hy,hu,hv,ho⟩ := b.sizes
  obtain ⟨wp,vp,up⟩ := s.bounds
  let S := h-F h+crossSum F x y
  have ss : mag S ≤ 8*U := by unfold S; have := tri (h-F h) (crossSum F x y); omega
  have ep := b.exact
  have tight : 2*h < 3*A → P ≤ 2*A-2*U := by
    have := s.big; simp only [mag] at hx hy hu hv ho; omega
  have bal : mag (P-(F h+S+fusedC F x y u+roundedZ F x y v)) ≤ 14*W := by
    simp only [err,mag,preC,preD,preZ] at cc cd cz
    unfold mag at ho
    change mag (P-(F h+S+F (preC F x y u)+F (preZ F x y v))) ≤ _
    simp only [S,mag,preC,preZ]
    unfold fusedD at cz ⊢
    omega
  obtain ⟨j,large,sm⟩ := finish s r ss hc hz b.cap.1 b.cap.2 tight bal
  exact ⟨truncation s.double r b.cross b.lead.2.2 (by omega) large,
    fun t => truncation s.toScale r b.cross (Int.dvd_trans (Int.dvd_mul_left _ _) b.lead.2.2) j (sm t)⟩

end Binary
#print axioms Binary.reverse
