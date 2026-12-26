import Std

/-! Sections 7–8. All computations use integers. Write q=2^p,
k=t/2. A coordinate at level j denotes a multiple of u^j.
The two parities have q=4k² or q=2k². -/
namespace Mixed
-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

-- Exact products and sums returning a rounded head h and residual e.
-- In local units the exact value is x/d and the residual is e/d.
-- m is the spacing in those units. All heads tested here are interior.
def Cell (q m x d h e : Int) :=
  0 < m ∧ 0 < d ∧ q*m < 2*h ∧ h < q*m ∧ h%m = 0 ∧
  x = h*d+e ∧
  ((-(m*d) < 2*e ∧ 2*e < m*d) ∨
    ((2*e = -(m*d) ∨ 2*e = m*d) ∧ h%(2*m) = 0))

-- Magnitudes strictly below q integer units are exact at precision p.
def Short (q x : Int) := -q < x ∧ x < q

-- Input coordinates are X,Y at level 1, l,m at level 2, n at level 3.
-- All five words are positive. The RN condition uses the level 1 cell.
def Input (q X l Y m n : Int) :=
  Cell q 2 (X*q+l) q X l ∧ q ≤ 2*l ∧ l < q ∧
  q ≤ Y ∧ Y < 2*q ∧ Y%2 = 0 ∧ q ≤ m ∧ m < 2*q ∧ m%2 = 0 ∧
  q ≤ n ∧ n < 2*q ∧ n%2 = 0

def P (q X l Y m n : Int) := (X*q+l)*(Y*q*q+m*q+n)
def R (q r₀ r₁ r₂ : Int) := (r₀*q*q+r₁+r₂)*q*q

-- Offsets relative to the leading powers in the rounded products
-- A,B, sums w,v, fused C and reverse sum j, respectively.
structure Row where
  J : Int
  W : Int
  A : Int
  B : Int
  w : Int
  v : Int
  C : Int
  j : Int

def evenRow (k : Int) : Row :=
  ⟨6*k+6,4*k,8*k-8,4*k+2,12*k-8,48*k-8,-8*k,-8*k-32⟩
def oddRow (k : Int) : Row :=
  ⟨3*k+6,10*k,2*k-32,k+2,3*k-32,39*k-32,-14*k+8,-14*k-32⟩

def Shape (q k : Int) (u : Row) :=
  k%32 = 0 ∧
    ((128 ≤ k ∧ q = 4*k*k ∧ u = evenRow k) ∨
     (256 ≤ k ∧ q = 2*k*k ∧ u = oddRow k))

variable {q k : Int} {u : Row}

def X (q k : Int) := q+6*k
def l (q k : Int) := q-2*k
def Y (q : Int) (u : Row) := q+u.J
def m (q : Int) (u : Row) := 2*q-u.W
def n (q : Int) := 2*q-26
def H (q k : Int) (u : Row) := q+6*k+u.J+10
def exactP (q k : Int) (u : Row) := P q (X q k) (l q k) (Y q u) (m q u) (n q)
def r₁ (q : Int) (u : Row) := (u.v+9)*q
def r₂ (u : Row) := u.C-32
def returned (q k : Int) (u : Row) := R q (H q k u+2) (r₁ q u) (r₂ u)

-- A path through Algorithm 11. Heads H,e₀ are at level 1.
-- L,A,B,w,d,v,i,e₁ are at level 2. All other outputs are at level 3.
-- Exact transforms have the residual semantics of Section 1.
def Front (q k : Int) (u : Row) :=
  let A := 2*q+u.A
  let B := q+u.B
  let w := 3*q+u.w
  let v := 2*q+u.v
  let L := -q+36*k
  let a := 2*q
  let b := q-12*k
  let d := 2
  let C := 4*q+u.C
  let D := 3*q-28
  let Z := 5*q-32
  Input q (X q k) (l q k) (Y q u) (m q u) (n q) ∧
  Cell q 2 (X q k*Y q u) q (H q k u) L ∧
  Cell q 4 (X q k*m q u) q A a ∧
  Cell q 2 (l q k*Y q u) q B b ∧
  Cell q 4 (A+B) 1 w d ∧
  Cell q 4 (L+w) 1 v 0 ∧
  Cell q 4 (l q k*m q u+d*q*q) q C (2*q) ∧
  Cell q 4 (X q k*n q+b*q) q D (2*q-156*k) ∧
  Cell q 8 (D+a) 1 Z 4

def Back (q k : Int) (u : Row) :=
  let C := 4*q+u.C
  let Z := 5*q-32
  let j := 9*q+u.j
  let e₄ := u.C-32-u.j
  let v := 2*q+u.v
  let i := v+8
  let e₂ := q+u.j
  let e₁ := u.v+8
  Cell q 16 (C+Z) 1 j e₄ ∧
  Cell q 16 (0+j) 1 j 0 ∧
  Cell q 4 (v*q+j) q i e₂ ∧
  Cell q 2 (H q k u*q+i) q (H q k u+2) e₁ ∧
  -- First test emits, since the remainder u.j is nonzero.
  Cell q (64*k) (e₁*q+e₂) 1 (r₁ q u) u.j ∧ u.j ≠ 0 ∧ Short q u.j ∧
  -- e₃=0, so the second test gives the exact sum u.j. The final
  -- addition is exact as well. The discarded suffix is just zero.
  Short q e₄ ∧ u.j+e₄ = r₂ u ∧ Short q (r₂ u)

private theorem params (s : Shape q k u) :
    128 ≤ k ∧ 512*k ≤ q ∧ q%32 = 0 ∧ q%(64*k) = 0 ∧ 2*k*k ≤ q ∧ q ≤ 4*k*k := by
  obtain ⟨hm,s⟩ := s
  have h0 : k = 32*(k/32) := by omega
  have hd : q%(64*k) = 0 := by
    rcases s with ⟨_,h,_⟩|⟨_,h,_⟩
    · rw [h,show 4*k*k = (64*k)*(2*(k/32)) by
        calc
          _ = 4*k*(32*(k/32)) := by rw [← h0]
          _ = _ := by generalize k/32 = v; polys]
      exact Int.mul_emod_right _ _
    · rw [h,show 2*k*k = (64*k)*(k/32) by
        calc
          _ = 2*k*(32*(k/32)) := by rw [← h0]
          _ = _ := by generalize k/32 = v; polys]
      exact Int.mul_emod_right _ _
  have hh : q%32 = 0 := by
    rcases s with ⟨_,h,_⟩|⟨_,h,_⟩ <;>
      rw [h,Int.mul_emod,hm,Int.mul_zero] <;> decide
  rcases s with ⟨he,h,_⟩|⟨he,h,_⟩
  all_goals
    have := Int.mul_le_mul_of_nonneg_right he (show 0 ≤ k by omega)
    exact ⟨by omega,by polys,hh,hd,by polys,by polys⟩

-- All the steps except the first compression have fixed local mesh.
local macro "cellProof" : tactic => `(tactic| (
  refine ⟨by decide,by omega,by omega,by omega,by omega,by first | rfl | polys,?_⟩
  first | apply Or.inl; constructor <;> omega
        | apply Or.inr; constructor <;> omega))

set_option maxHeartbeats 2000000 in
theorem front (s : Shape q k u) : Front q k u := by
  obtain ⟨hk,hq,h32,_,_,_⟩ := params s
  obtain ⟨hm,hs⟩ := s
  rcases hs with ⟨_,he,rfl⟩|⟨_,he,rfl⟩
  all_goals
    simp only [Front, Input, X, l, Y, m, n, H, evenRow, oddRow]
    refine ⟨⟨?_,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals cellProof

-- At the first compression the spacing at level 3 is 32t=64k.
-- The two factors of the rounded coordinate are both explicit.
private theorem emit {v j : Int} (hk : 128 ≤ k) (hq : 512*k ≤ q)
    (hd : q%(64*k) = 0) (hv : 32*k < v+9 ∧ v+9 < 64*k)
    (hj : -32*k < j ∧ j < 0) :
    Cell q (64*k) ((v+8)*q+(q+j)) 1 ((v+9)*q) j := by
  have hp : 0 < q := by omega
  have := Int.mul_lt_mul_of_pos_right hv.1 hp
  have := Int.mul_lt_mul_of_pos_right hv.2 hp
  refine ⟨by omega,by decide,by polys,by polys,?_,by polys,Or.inl ⟨by omega,by omega⟩⟩
  rw [Int.mul_emod,hd,Int.mul_zero,Int.zero_emod]

set_option maxHeartbeats 1000000 in
theorem back (s : Shape q k u) : Back q k u := by
  obtain ⟨hk,hq,h32,hd,_,_⟩ := params s
  obtain ⟨hm,hs⟩ := s
  rcases hs with ⟨_,he,rfl⟩|⟨_,he,rfl⟩
  all_goals
    simp only [Back, H, r₁, r₂, evenRow, oddRow, Short]
    refine ⟨?_,?_,?_,?_,emit hk hq hd (by omega) (by omega),by omega,by omega,
      by omega,by omega,by omega⟩
    all_goals cellProof


-- Multiplying through by q⁵, the four nonzero losses are l*n,
-- 2q², (2q-156k)q and 4q². The reverse sum contributes zero.
private theorem cell_eq {m x d h e : Int} (c : Cell q m x d h e) :
    x = h*d+e := c.2.2.2.2.2.1

set_option maxHeartbeats 1000000 in
theorem error_identity (f : Front q k u) (g : Back q k u) :
    exactP q k u - returned q k u = 10*q*q-160*k*q-26*q+52*k := by
  obtain ⟨_,c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈⟩ := f
  obtain ⟨c₉,_,c₁₀,c₁₁,c₁₂,_,_,_,c₁₃,_⟩ := g
  have h₁ := congrArg (fun a : Int => a*q*q*q) (cell_eq c₁)
  have h₂ := congrArg (fun a : Int => a*q*q) (cell_eq c₂)
  have h₃ := congrArg (fun a : Int => a*q*q) (cell_eq c₃)
  have h₄ := congrArg (fun a : Int => a*q*q*q) (cell_eq c₄)
  have h₅ := congrArg (fun a : Int => a*q*q*q) (cell_eq c₅)
  have h₆ := congrArg (fun a : Int => a*q) (cell_eq c₆)
  have h₇ := congrArg (fun a : Int => a*q) (cell_eq c₇)
  have h₈ := congrArg (fun a : Int => a*q*q) (cell_eq c₈)
  have h₉ := congrArg (fun a : Int => a*q*q) (cell_eq c₉)
  have h₁₀ := congrArg (fun a : Int => a*q*q) (cell_eq c₁₀)
  have h₁₁ := congrArg (fun a : Int => a*q*q*q) (cell_eq c₁₁)
  have h₁₂ := congrArg (fun a : Int => a*q*q) (cell_eq c₁₂)
  have h₁₃ := congrArg (fun a : Int => a*q*q) c₁₃
  clear c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂ c₁₃
  unfold exactP P returned R
  dsimp only [l,n] at *
  polys

-- Bound P using factors (1+3tu+u), (1+3tu+8u). These are
-- denominators before removing q⁵.
private theorem product_size (s : Shape q k u) :
    q*q*q*q*q < exactP q k u ∧ exactP q k u < (q+14*k)*q*q*q*q := by
  obtain ⟨hk,hq,_,_,_,_⟩ := params s
  have hp : 0 < q := by omega
  have hj : 0 < u.J ∧ u.J ≤ 6*k+6 ∧ 2 ≤ u.W ∧ u.W ≤ 10*k := by
    rcases s.2 with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp only [evenRow,oddRow] <;> omega
  let A := X q k*q+l q k
  let B := Y q u*q*q+m q u*q+n q
  have h1 := Int.mul_pos (show 0 < k by omega) hp
  have h2 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hp)
  have h3 := Int.mul_pos (show 0 < u.J from hj.1) hp
  have h4 := Int.mul_le_mul_of_nonneg_right hj.2.1 (Int.le_of_lt hp)
  have h5 := Int.mul_le_mul_of_nonneg_right hj.2.2.1 (Int.le_of_lt hp)
  have h6 := Int.mul_le_mul_of_nonneg_right hj.2.2.2 (Int.le_of_lt hp)
  have h7 := Int.mul_pos h3 hp
  have h8 := Int.mul_le_mul_of_nonneg_right h4 (Int.le_of_lt hp)
  have ha : q*q < A ∧ A ≤ (q+6*k+1)*q := by
    unfold A X l
    constructor <;> polys
  have hb : q*q*q < B ∧ B ≤ (q+6*k+8)*q*q := by
    unfold B Y m n
    constructor <;> polys
  have h9 := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ k by omega)
  have h10 := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hp)
  have h11 : (q+6*k+1)*(q+6*k+8) < (q+14*k)*q := by polys
  have hh := Int.mul_pos hp hp
  have hhh := Int.mul_pos hh hp
  have h12 := Int.mul_lt_mul_of_pos_right ha.1 hhh
  have h13 := Int.mul_lt_mul_of_pos_left hb.1 (Int.lt_trans hh ha.1)
  have h14 := Int.mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ B by omega)
  have h15 := Int.mul_le_mul_of_nonneg_left hb.2 (show 0 ≤ (q+6*k+1)*q by omega)
  have h16 := Int.mul_lt_mul_of_pos_right h11 hhh
  change q*q*q*q*q < A*B ∧ A*B < _
  constructor <;> polys

-- gap is 10 minus the normalized error, multiplied by P in q⁻⁵ units.
def gap (q k : Int) (u : Row) :=
  10*exactP q k u-(exactP q k u-returned q k u)*q*q*q

theorem rate (s : Shape q k u) :
    0 < returned q k u ∧ returned q k u < exactP q k u ∧
    2*k*exactP q k u < gap q k u*q ∧
    gap q k u*q < 151*(2*k)*exactP q k u := by
  obtain ⟨hk,hq,_,_,_,_⟩ := params s
  have hp : 0 < q := by omega
  have he := error_identity (front s) (back s)
  obtain ⟨hl,hu⟩ := product_size s
  have hm := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hp)
  have hh := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt hp)
  have hi := Int.mul_pos (show 0 < k by omega) hp
  have ht : 150*k*q < 10*q*q-(exactP q k u-returned q k u) ∧
      10*q*q-(exactP q k u-returned q k u) < 162*k*q := by constructor <;> polys
  have hd : exactP q k u-returned q k u < 10*q*q ∧
      0 < exactP q k u-returned q k u := by constructor <;> polys
  have hq2 := Int.mul_pos hp hp
  have hq3 := Int.mul_pos hq2 hp
  have hq4 := Int.mul_pos hq3 hp
  have hr := Int.mul_lt_mul_of_pos_right (show 10 < q*q*q by
    have := Int.mul_le_mul_of_nonneg_right (show 11 ≤ q by omega) (Int.le_of_lt hq2)
    polys) hq2
  have h1 := Int.mul_lt_mul_of_pos_right ht.1 hq4
  have h2 := Int.mul_lt_mul_of_pos_right ht.2 hq4
  have h3 := Int.mul_lt_mul_of_pos_right hl hp
  have h4 := Int.mul_lt_mul_of_pos_right hu hp
  have h5 := Int.mul_lt_mul_of_pos_left hl (show 0 < k by omega)
  have h6 := Int.mul_lt_mul_of_pos_left hu (show 0 < k by omega)
  have h7 := Int.mul_le_mul_of_nonneg_right
    (Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ k by omega)) (Int.le_of_lt hq4)
  unfold gap
  refine ⟨?_,?_,?_,?_⟩ <;> polys


-- Realize the shape at every precision, including both parities.
private theorem step_power (p : Nat) :
    0 < (2:Int)^p ∧ p+1 ≤ (2:Int)^p := by
  induction p with
  | zero => decide
  | succ p ih => rw [Int.pow_succ]; omega

private theorem add_power (a b : Nat) : (2:Int)^(a+b) = 2^a*2^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ 2 b,Int.mul_assoc]

theorem precision (p : Nat) (hp : 16 ≤ p) :
    ∃ (k : Int) (u : Row), Shape (2^p) k u ∧
      (2*k)*(2*k) = (if p%2=0 then (2:Int)^p else 2*2^p) := by
  let a := (p-16)/2
  have hpow : (2:Int)^(16+2*a) = 65536*(2:Int)^a*2^a := by
    rw [show 16+2*a = 16+a+a by omega]
    rw [add_power,add_power]
    rfl
  have hh := (step_power a).1
  by_cases h : p%2 = 0
  · refine ⟨128*2^a,evenRow (128*2^a),?_,?_⟩
    · rw [show (2:Int)^p = 65536*(2:Int)^a*2^a by
        exact (congrArg (fun b : Nat => (2:Int)^b) (show p = 16+2*a by unfold a; omega)).trans hpow]
      exact ⟨by omega,Or.inl ⟨by omega,by generalize (2:Int)^a = b; polys,rfl⟩⟩
    · rw [if_pos h, show (2:Int)^p = 65536*(2:Int)^a*2^a by
        exact (congrArg (fun b : Nat => (2:Int)^b) (show p = 16+2*a by unfold a; omega)).trans hpow]
      generalize (2:Int)^a = b
      polys
  · have hq : (2:Int)^p = 65536*(2:Int)^a*2^a*2 := by
      have e := congrArg (fun b : Nat => (2:Int)^b) (show p = 16+2*a+1 by unfold a; omega)
      exact e.trans (by dsimp; rw [Int.pow_succ,hpow])
    refine ⟨256*2^a,oddRow (256*2^a),?_,?_⟩
    · rw [hq]
      exact ⟨by omega,Or.inr ⟨by omega,by generalize (2:Int)^a = b; polys,rfl⟩⟩
    · rw [if_neg h,hq]
      generalize (2:Int)^a = b
      polys

theorem every_precision (p : Nat) (hp : 16 ≤ p) :
    let q : Int := 2^p
    ∃ k u, Shape q k u ∧ Front q k u ∧ Back q k u ∧
      exactP q k u-returned q k u = 10*q*q-160*k*q-26*q+52*k ∧
      0 < returned q k u ∧ returned q k u < exactP q k u ∧
      2*k*exactP q k u < gap q k u*q ∧
      gap q k u*q < 151*(2*k)*exactP q k u := by
  obtain ⟨k,u,s,_⟩ := precision p hp
  exact ⟨k,u,s,front s,back s,error_identity (front s) (back s),rate s⟩

-- For any rational coefficient A/B strictly below ten, an even
-- precision already contradicts that proposed uniform upper bound.
theorem sharp_lower (A B : Int) (hB : 0 < B) (hA : A < 10*B) :
    ∃ (p : Nat) (k : Int) (u : Row), 16 ≤ p ∧ Shape (2^p) k u ∧
      Front (2^p) k u ∧ Back (2^p) k u ∧
      A*exactP (2^p) k u <
        B*(exactP (2^p) k u-returned (2^p) k u)*2^p*2^p*2^p := by
  let a := (151*B).toNat
  let p := 16+a+a
  let k := 128*(2:Int)^a
  let q := (2:Int)^p
  let u := evenRow k
  have ht := step_power a
  have ha : (151*B).toNat = a := rfl
  have hk : 151*B ≤ k := by unfold k; omega
  have hq : q = 4*k*k := by
    unfold q p k
    rw [add_power,add_power]
    change 65536*(2:Int)^a*2^a = 4*(128*2^a)*(128*2^a)
    generalize (2:Int)^a = j
    polys
  have s : Shape q k u := ⟨by unfold k; omega,Or.inl ⟨by omega,hq,rfl⟩⟩
  refine ⟨p,k,u,by unfold p; omega,s,front s,back s,?_⟩
  change A*exactP q k u < B*(exactP q k u-returned q k u)*q*q*q
  obtain ⟨hr,he,_,hg⟩ := rate s
  have hp := Int.lt_trans hr he
  have hpp : 0 < q := by rw [hq]; exact Int.mul_pos (by omega) (by omega)
  have h1 := Int.mul_lt_mul_of_pos_left hg hB
  have h2 := Int.mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*k by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right (show 151*B*(2*k) ≤ q by
    apply Int.le_trans h2
    rw [hq,← Int.mul_assoc,Int.mul_comm k 2]
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)) (Int.le_of_lt hp)
  have h4 := Int.mul_le_mul_of_nonneg_right (show A+1 ≤ 10*B by omega)
    (Int.le_of_lt (Int.mul_pos hp hpp))
  unfold gap at h1
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hpp)
  generalize exactP q k u = x at *
  generalize returned q k u = y at *
  polys

end Mixed
#print axioms Mixed.sharp_lower
#print axioms Mixed.front
#print axioms Mixed.back
#print axioms Mixed.error_identity
#print axioms Mixed.rate
#print axioms Mixed.precision
#print axioms Mixed.every_precision
