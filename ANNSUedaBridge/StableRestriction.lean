module

public import ANNSUedaBridge.ReducedPicard

/-! # ANNS IV.6.13. The additive statement IV.2.30 in degree one. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Line.InfinitesimalLayer
namespace Logarithmic
set_option Elab.async false
set_option maxHeartbeats 420000
variable {J : Type} {Ω : Set X} {U V : Opens C} {m n : ℕ}


open Oka.Grauert Oka.Stein Oka.Grauert.Serre
open ANNS.ChapterIV.GermCohomology Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

open scoped Line.GlobalJet

open AnalyticPicard AnalyticGerm FormalCoefficient

/-- The vector subspace associated to the additive group in (284). -/
def formalSubspace (C : Set X) : Submodule ℂ (convergent C).HOne :=
  ⨅ n, (linearRestriction C n).ker

theorem formalSubspace_mem {x : (convergent C).HOne} :
    x ∈ formalSubspace C ↔ x ∈ Kfor C := by
  rw [formalSubspace, Submodule.mem_iInf, mem_Kfor]
  rfl

theorem stable_from (hs : FiniteDimensional ℂ (convergent C).HOne) :
    ∃ n,∀ m ≥ n,formalSubspace C = (linearRestriction C m).ker := by
  obtain ⟨n,e⟩ := kernel_stable hs
  refine ⟨n,fun m h => le_antisymm (iInf_le _ m) (fun x hx => ?_)⟩
  rw [formalSubspace_mem,← e]
  exact lower_restriction x h hx

theorem separated_iff : formalSubspace C = ⊥ ↔ Kfor C = ⊥ := by
  rw [eq_bot_iff,eq_bot_iff]
  exact ⟨fun h x hx => h ((formalSubspace_mem).mpr hx),
    fun h x hx => h (formalSubspace_mem.mp hx)⟩

theorem finite_codomain_kernel (hs : ¬ FiniteDimensional ℂ (convergent C).HOne)
    (hf : FiniteDimensional ℂ (jets C n).HOne) :
    ∃ x : (convergent C).HOne,x ≠ 0 ∧ restriction C n x = 0 := by
  by_contra! h
  apply hs
  apply FiniteDimensional.of_injective (f := linearRestriction C n)
  exact (injective_iff_map_eq_zero _).mpr (fun x hx => by_contradiction (fun e => h x e hx))

end Logarithmic

end
end ANNS.ChapterIV.SmoothCurve
