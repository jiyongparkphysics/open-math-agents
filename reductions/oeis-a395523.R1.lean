import OMAStatements.S_oeis_a395523

/-! Separate the two conjectures numbered by Jianing Song in OEIS A395523. -/
namespace OMA.R_oeis_a395523_R1

def H1 : Prop := OMA.S_oeis_a395523.conjectureOne
def H2 : Prop := OMA.S_oeis_a395523.conjectureTwo

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395523.main := by
  intro h₁ h₂
  exact ⟨h₁, h₂⟩

end OMA.R_oeis_a395523_R1
