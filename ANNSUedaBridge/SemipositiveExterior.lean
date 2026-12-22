module

public import ANNSUedaBridge.SemipositiveWeights

/-! # ANNS V.2.1. Complete the divisor atlas by the canonical frame outside its support. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)

namespace Divisor
variable (D : Divisor E Z J)

def domain : Option J → Set X
  | none => Zᶜ
  | some i => D.patch i

def equation : Option J → X → ℂ
  | none => fun _ => 1
  | some i => D.eqn i

def scalar : Option J → Option J → X → ℂ
  | none, none => fun _ => 1
  | some i, none => D.eqn i
  | none, some j => fun x => (D.eqn j x)⁻¹
  | some i, some j => D.unit i j

theorem scalar_ne (i j : Option J) (x : X) (hx : x ∈ D.domain i ∩ D.domain j) :
    D.scalar i j x ≠ 0 := by
  cases i <;> cases j
  · exact one_ne_zero
  · exact inv_ne_zero (D.nz _ _ ⟨hx.2,hx.1⟩)
  · exact D.nz _ _ hx
  exact D.nonzero _ _ _ hx

theorem scalar_relation (i j : Option J) (x : X) (hx : x ∈ D.domain i ∩ D.domain j) :
    D.equation i x = D.scalar i j x * D.equation j x := by
  cases i <;> cases j
  · exact (mul_one _).symm
  · exact (inv_mul_cancel₀ (D.nz _ _ ⟨hx.2,hx.1⟩)).symm
  · exact (mul_one _).symm
  exact D.relation _ _ _ hx

theorem scalar_law (i j k : Option J) (x : X)
    (hx : x ∈ D.domain i ∩ D.domain j ∩ D.domain k) :
    D.scalar i j x * D.scalar j k x = D.scalar i k x := by
  by_cases hz : x ∈ Z
  · cases i <;> cases j <;> cases k <;> simp only [domain,mem_inter_iff,mem_compl_iff,hz,
      not_true_eq_false,false_and,and_false] at hx
    exact D.law _ _ _ _ hx
  have hn : D.equation k x ≠ 0 := by
    cases k
    · exact one_ne_zero
    exact D.nz _ _ ⟨hx.2,hz⟩
  apply mul_right_cancel₀ hn
  rw [mul_assoc,← D.scalar_relation j k _ ⟨hx.1.2,hx.2⟩,← D.scalar_relation i j _ hx.1,
    ← D.scalar_relation i k _ ⟨hx.1.1,hx.2⟩]

theorem scalar_hol (i j : Option J) :
    ContMDiffOn Iₑ 𝓘(ℂ) ∞ (D.scalar i j) (D.domain i ∩ D.domain j) := by
  cases i <;> cases j
  · exact contMDiffOn_const
  · intro x hx
    exact ((D.hol _).mono inter_subset_right x hx).inv₀ (D.nz _ _ ⟨hx.2,hx.1⟩)
  · exact (D.hol _).mono inter_subset_left
  exact D.hol_unit _ _

end Divisor

end
end ANNS.ChapterV.DiscWeights
