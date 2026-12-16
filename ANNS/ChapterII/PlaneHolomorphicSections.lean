module

public import ANNS.ChapterII.PlaneDolbeaultSequence

/-! # ANNS Exercise II.1. Intrinsic identification of the kernel on every open set -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology Metric

namespace ANNS.ChapterII

open scoped ContDiff Manifold
open FunctionRegularity SheafModules CauchyOperator ANNS.OneVariable.Radial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace PlaneDolbeault

variable {Ω : Opens ℂ} {U V : Opens (TopCat.of Ω)}

def value (f : (O Ω).val.obj (op U)) : U → ℂ :=
  (show (smooth Ω).ring U from (kernel.ι (d Ω)).val.app (op U) f).val

theorem value_injective (U : Opens (TopCat.of Ω)) :
    Function.Injective (value (U := U)) := by
  intro f g h
  exact (mono_iff_sections_injective _ (kernel.ι (d Ω))).mp inferInstance U (Subtype.ext h)

theorem value_res (i : V ⟶ U) (f : (O Ω).val.obj (op U)) (x : V) :
    value (U := V) ((O Ω).val.map i.op f) x = value f ⟨x.val,i.le x.property⟩ := by
  have e := ConcreteCategory.congr_hom ((kernel.ι (d Ω)).val.naturality i.op) f
  exact congrArg (fun g : (smooth Ω).ring V ↦ g.val x) e

theorem range_iff {g : (smooth Ω).ring U} :
    g ∈ Set.range ((kernel.ι (d Ω)).val.app (op U)) ↔ coeff g = 0 := by
  let F := SheafOfModules.evaluation.{0} (scalars Ω).sheaf (op U)
  obtain ⟨⟨_,h⟩,_⟩ := (definition_3_38_left F).mp inferInstance (row Ω) (shortExact Ω)
  change g ∈ LinearMap.range (F.map (row Ω).f).hom ↔ _
  rw [show LinearMap.range (F.map (row Ω).f).hom = LinearMap.ker (F.map (row Ω).g).hom
    from h.moduleCat_range_eq_ker]
  rfl

/-- An intrinsic test on the open image in ℂ. The choice of extension outside that open
does not affect the criterion. -/
theorem holomorphic_sections (g : U → ℂ) :
    g ∈ Set.range (value (U := U)) ↔
      DifferentiableOn ℂ (extFun g) (Set.range (coord (U := U))) := by
  constructor
  · rintro ⟨f,rfl⟩
    let a : (smooth Ω).ring U := (kernel.ι (d Ω)).val.app (op U) f
    exact (coeff_zero_iff a).mp (range_iff.mp ⟨f,rfl⟩)
  · intro hg
    have hs : g ∈ (smooth Ω).ring U := by
      apply (smooth_iff g).mpr
      intro x hx
      exact ((hg.analyticAt ((coord_range U).mem_nhds hx)).restrictScalars
        (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    obtain ⟨f,hf⟩ := (range_iff (g := ⟨g,hs⟩)).mpr ((coeff_zero_iff _).mpr hg)
    exact ⟨f,congrArg (fun a : (smooth Ω).ring U ↦ a.val) hf⟩

end PlaneDolbeault

end ANNS.ChapterII
