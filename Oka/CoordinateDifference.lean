module

public import Oka.CoordinateVariables

/-! One-variable division with holomorphic dependence on all remaining coordinates, in the ring of analytic germs. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Grauert.Coordinate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Oka Oka.HolGerm Oka.Cartan RingTheory.Sequence
variable {I : Type} [Fintype I] {i j : I} {l : List I}

omit [Fintype I] in
theorem project_add (i : I) (z : Space I) :
    project [i] z + z i • (Pi.single i 1 : Space I) = z := by
  ext j
  by_cases e : j = i <;> simp [project,e]

theorem difference (i : I) (a : GermRing I) :
    ∃ b : GermRing I, a - evaluate [i] a = b * variableAt i := by
  obtain ⟨f,hf,rfl⟩ := repr a
  let v := (Pi.single i 1 : Space I)
  let g := fun z : Space I => slopeAt v f (project [i] z) (z i)
  have hg : AnalyticAt ℂ g 0 := by
    have h := slope_hol (e := v) hf 0 (by simpa)
    exact h.comp_of_eq (f := fun z => (project [i] z,z i))
      ((project_hol [i] 0).prod (analytic_coord i 0)) (by simp [project_zero])
  refine ⟨ofFun g hg,Subtype.ext ?_⟩
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun z => ?_
  change f z - f (project [i] z) = slopeAt v f (project [i] z) (z i) * z i
  by_cases ez : z i = 0
  · have he := project_add i z
    rw [ez,zero_smul,add_zero] at he
    rw [ez,mul_zero,he,sub_self]
  · rw [slope_value _ ez,div_mul_cancel₀ _ ez,show project [i] z + z i • v = z from
      project_add i z]
end Oka.Grauert.Coordinate
