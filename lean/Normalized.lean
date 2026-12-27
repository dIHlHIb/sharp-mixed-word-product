import LocalData
namespace Binary
variable {q H a b c X l Y m n : Int} {F : Int → Int}

theorem normalized {t} (s : Base q H a b c) (f : Upper.Format q t) (r : Nearest q F)
    (i : Inputs q H a X l Y m n) : Bound q t X l Y m n F :=
  execution s f r i (localData s r i)

theorem normalizedExample :
    ∃ F, Nearest 64 F ∧ Inputs 64 262144 4096 262144 0 262144 0 0 ∧
      Bound 64 8 262144 0 262144 0 0 F := by
  have s := chooseBase 6 (by decide) Power.one
  have f : Upper.Format 64 8 := by constructor <;> decide
  obtain ⟨F,_,r,_,i,_⟩ := exampleExecution s f
  exact ⟨F,r,i,normalized s f r i⟩

end Binary
#print axioms Binary.normalized
#print axioms Binary.normalizedExample
