import Estimate
namespace Binary
variable {q A U V W h x y u v o P t : Int} {F : Int → Int}

theorem strict (s : Units q A U V W) (r : Nearest q F) (b : Front q A U V W h x y u v o P F)
    (f : Upper.Format q t) (p : Denom q A W h P o)
    (loc : 2*h < 3*A → Hard q A W P (mag o) (err F (preC F x y u))
      (err F (preD F y v)) (err F (preZ F x y v))) :
    q*(q*q*q*mag (P-result F h x y u v)) < (10*q-t)*P := by
  let Q := q*q*q
  have pos := s.prec.pos
  have hp : 0 < Q := Int.mul_pos (Int.mul_pos pos pos) pos
  have aw : Q*W = A := by unfold Q; rw [Int.mul_assoc,Int.mul_assoc,← s.vw,← s.uv,← s.au]
  have lift {m n} (e : m ≤ n) := Int.mul_le_mul_of_nonneg_left e (Int.le_of_lt hp)
  have ub {k m} (e : m ≤ k*W) : Q*m ≤ k*A := by
    have := lift e; rwa [Int.mul_left_comm Q k,aw] at this
  have one {m} (e : m ≤ W) : Q*m ≤ A := by rw [← aw]; exact lift e
  have co {m k} (e : q*m ≤ k*W) : q*(Q*m) ≤ k*A := by
    rw [Int.mul_left_comm]; exact ub e
  have high {m} (e : A < Q*m) : W < m := by
    rw [← aw] at e; exact Int.lt_of_mul_lt_mul_left e (Int.le_of_lt hp)
  have half {m} (e : 2*m ≤ W) : 2*(Q*m) ≤ A := by rw [Int.mul_left_comm]; exact one e
  obtain ⟨_,_,_,_,⟨c,d,z⟩,cd⟩ := forward s r b
  obtain ⟨⟨a,alt⟩,b'⟩ := truncCosts s r b
  apply Upper.strict (W:=A) (l:=Q*mag o) (c:=Q*err F (preC F x y u))
    (d:=Q*err F (preD F y v)) (z:=Q*err F (preZ F x y v)) (T:=Q*mag (trunc F h x y u v)) f
  refine ⟨⟨by rw [← aw]; exact Int.mul_pos hp s.pw.pos,b.cap.1⟩,?_,co p.omitted,?_⟩
  · have := lift (balance b); simp only [Int.mul_add] at this; exact this
  by_cases sm : 2*h < 3*A
  · obtain ⟨c',d'⟩ := cd sm
    obtain ⟨a',alt'⟩ := b' sm
    right
    refine ⟨p.small,⟨ub c',ub d',ub z⟩,⟨by rw [Int.mul_left_comm]; exact ub a',?_⟩,?_⟩
    · rcases alt' with e | ⟨e,h'⟩
      · left; rw [e,Int.mul_zero]
      exact .inr ⟨e.imp half half,h'.imp one (fun h => ⟨ub h.1,ub h.2⟩)⟩
    intro _ ol oc od oz
    obtain ⟨I,J,K,M,N,B₁,B₂,l,m,D,σ,τ,g,e,hs,low,ln,ce⟩ :=
      loc sm (high ol) (high oc) (high od) (Int.lt_of_mul_lt_mul_left
        (by rw [Int.mul_left_comm,aw]; exact oz) (Int.le_of_lt hp))
    refine ⟨I,J,K,M,N,B₁,B₂,l,m,D,σ,τ,g,e,hs,low,co ln,?_⟩
    rw [Int.mul_left_comm,ce,Int.mul_left_comm Q,aw]
  left
  refine ⟨p.large (by omega),⟨ub c,ub d,ub z⟩,ub a,?_⟩
  exact alt.imp (fun e => by rw [e,Int.mul_zero]) (fun e => e.imp one one)

end Binary
#print axioms Binary.strict
