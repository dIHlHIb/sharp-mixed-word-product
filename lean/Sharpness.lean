import Witness
namespace Binary
open Mixed
variable {q k : Int} {u : Row} {F : Int → Int}
local macro "identityInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero]
  try simp only [← Int.mul_assoc]
  all_goals omega))
local macro "normInt" : tactic => `(tactic| (
  try simp only [Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm,Int.mul_one,Int.one_mul,Int.zero_mul,Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

theorem atPrecision (p : Nat) (hp : 6 ≤ p) : Precision (2^p) := by
  obtain ⟨_,f⟩ := Upper.format p hp
  exact ⟨f.size,by have := f.mod4; omega⟩

def NearTen (q P R : Int) :=
  let deficit := 10*P-(P-R)*q*q*q
  0 < R ∧ R < P ∧
    ∃ s : Int, 0 < s ∧ q ≤ s*s ∧ s*s ≤ 2*q ∧
      s*P < deficit*q ∧ deficit*q < 151*s*P

theorem everyPrecision (p : Nat) (hp : 16 ≤ p) :
    let q : Int := 2^p
    ∃ F, Nearest q F ∧ EvenCells q F ∧
      ∀ G, Nearest q G → EvenCells q G →
      ∃ X l Y m n, Admissible q X l Y m n ∧
        Sharp q ((X+l)*(Y+m+n)) (product G X l Y m n) ∧
        NearTen q ((X+l)*(Y+m+n)) (product G X l Y m n) := by
  have a := atPrecision p (by omega)
  obtain ⟨F,r,e⟩ := cells a
  refine ⟨F,r,e,?_⟩
  intro G g c
  obtain ⟨k,u,h,hs⟩ := precision p hp
  let q : Int := 2^p
  obtain ⟨i,out⟩ := witness a ⟨p,rfl⟩ c g h
  obtain ⟨pos,lt,lo,hi⟩ := rate h
  have eq : (X q k*q+l q k)*(Y q u*q*q+m q u*q+n q) = exactP q k u := rfl
  refine ⟨_,_,_,_,_,i,main p (by omega) g i (by rw [eq]; exact Int.ne_of_gt (Int.lt_trans pos lt)),?_⟩
  rw [out,eq]
  refine ⟨pos,lt,2*k,?_,?_,?_,lo,hi⟩
  · rcases h.2 with ⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  all_goals have := a.size; split at hs <;> omega

theorem least (A B : Int) (b : 0 < B) (h : A < 10*B) :
    ∃ p : Nat, 16 ≤ p ∧
      let q : Int := 2^p
      ∃ F X l Y m n, Nearest q F ∧ EvenCells q F ∧ Admissible q X l Y m n ∧
        let P := (X+l)*(Y+m+n)
        0 < P ∧ A*P < B*mag (P-product F X l Y m n)*q*q*q := by
  obtain ⟨p,k,u,hp,s,_,_,lt⟩ := sharp_lower A B b h
  have a := atPrecision p (by omega)
  obtain ⟨F,r,e⟩ := cells a
  obtain ⟨i,out⟩ := witness a ⟨p,rfl⟩ e r s
  obtain ⟨pos,hi,_⟩ := rate s
  refine ⟨p,hp,F,_,_,_,_,_,r,e,i,?_⟩
  change 0 < exactP _ k u ∧ A*exactP _ k u < B*mag (exactP _ k u-product _ _ _ _ _ _)*_*_ * _
  rw [out,mag_pos (by omega)]
  exact ⟨by omega,lt⟩

def exampleRate := everyPrecision 16 (by decide)
end Binary
#print axioms Binary.everyPrecision
#print axioms Binary.least
#print axioms Binary.exampleRate
