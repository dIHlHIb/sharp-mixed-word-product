import Words
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

-- Δ > √q |P| is encoded without irrational constants.
def Sharp (q P R : Int) :=
  let Δ := 10*q*mag P - q*(q*q*q*mag (P-R))
  0 < Δ ∧ q*(mag P*mag P) < Δ*Δ

theorem clearRoot {t P R : Int} (f : Upper.Format q t) (nz : P ≠ 0)
    (bound : q*(q*q*q*mag (P-R)) < (10*q-t)*mag P) : Sharp q P R := by
  let Δ := 10*q*mag P - q*(q*q*q*mag (P-R))
  have mp : 0 < mag P := by unfold mag; omega
  have lo := Int.mul_pos (show 0 < t by have := f.low; omega) mp
  have lt : t*mag P < Δ := by unfold Δ; rw [Int.sub_mul] at bound; omega
  have h := Int.mul_self_lt_mul_self (Int.le_of_lt lo) lt
  have := Int.mul_le_mul_of_nonneg_right f.root.2 (Int.le_of_lt (Int.mul_pos mp mp))
  exact ⟨by change 0 < Δ; omega,show _ < Δ*Δ by normInt⟩

theorem main (p : Nat) (hp : 6 ≤ p) (r : Nearest (2^p) F)
    (i : Admissible (2^p) X l Y m n) (nz : (X+l)*(Y+m+n) ≠ 0) :
    Sharp (2^p) ((X+l)*(Y+m+n)) (product F X l Y m n) := by
  obtain ⟨t,f⟩ := Upper.format p hp
  obtain ⟨a,b,H,u,v,w,pa,pb,s,j⟩ := normalize p hp i nz
  have factor := pa.mul pb
  obtain ⟨G,g,e⟩ := extend s.prec r factor
  have bd := normalized s f g j
  have eq : (a*X+a*l)*(b*Y+b*m+b*n) = a*b*((X+l)*(Y+m+n)) := by normInt
  have positive := (products s g j).cap.1
  have ab := mag_pos (Int.le_of_lt positive)
  rw [eq,mag_mul] at ab
  simp only [Bound] at bd
  rw [eq,product_scale factor.nz e,← Int.mul_sub,mag_mul,← ab] at bd
  apply clearRoot f nz
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Power.pos factor))
  normInt

theorem exampleMain :
    ∃ F, Nearest 64 F ∧ Admissible 64 (-64) 0 4096 (-64) 1 ∧
      ((-64:Int)+0)*(4096+(-64)+1) ≠ 0 ∧
      Sharp 64 (((-64:Int)+0)*(4096+(-64)+1)) (product F (-64) 0 4096 (-64) 1) := by
  have p : Precision 64 := ⟨by decide,by decide⟩
  obtain ⟨F,r⟩ := existsNearest p
  have w : Word 64 (-64) := ⟨2,⟨1,rfl⟩,⟨-32,rfl⟩,by decide⟩
  have i : Admissible 64 (-64) 0 4096 (-64) 1 :=
    ⟨⟨w,by intros; unfold mag; omega⟩,⟨.zero p,⟨128,⟨7,rfl⟩,⟨32,rfl⟩,by decide⟩,w,
      ⟨1,.one,⟨1,rfl⟩,by decide⟩⟩,.inr ⟨4096,⟨12,rfl⟩,by decide⟩,.inr ⟨64,⟨6,rfl⟩,by decide⟩⟩
  exact ⟨F,r,i,by decide,main 6 (by decide) r i (by decide)⟩
end Binary
#print axioms Binary.main
#print axioms Binary.exampleMain
