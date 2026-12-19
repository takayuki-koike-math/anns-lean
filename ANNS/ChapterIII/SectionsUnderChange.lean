module

public import ANNS.ChapterIII.TopHilbertEmbedding
public import ANNS.ChapterIII.L2SectionUnique

/-! # ANNS III.2.111. Changing the metric of an L² class moves its section by the canonical fibre equivalence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096
variable (g' : Fundamental.Metric b)

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

omit [T2Space X] in
theorem majorant_change {B : X → ℝ} (hB : MemLp B 2 (dV g)) :
    MemLp (fun x ↦ B x / Real.sqrt (ratio g g' x)) 2 (dV g') := by
  have hm := hB.aestronglyMeasurable.mono_ac (volume_ac g g')
  have hd : AEStronglyMeasurable (fun x ↦ B x / Real.sqrt (ratio g g' x)) (dV g') :=
    (hm.aemeasurable.div (ratio_continuous g g').sqrt.aemeasurable).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hd).mpr
  simp only [div_pow,Real.sq_sqrt (ratio_pos g g' _).le]
  exact HodgeVolume.integrable_div g g' hB.integrable_sq

theorem section_change (he : Dominates g' g) (u : L2Forms g h n q) :
    ∀ᵐ x ∂dV g',sectionOf g' h (changeL2 g h g' he q u) x =
      changeFibre g h g' n q x (sectionOf g h u x) := by
  suffices ht : Represents g' h (changeL2 g h g' he q u)
      (fun x ↦ changeFibre g h g' n q x (sectionOf g h u x)) from
    (represents_eq_iff g' h (sectionOf_rep g' h _) ht).mp rfl
  obtain ⟨a,B,hB,ha,hx⟩ := sectionOf_rep g h u
  refine ⟨a,_,majorant_change g g' hB,?_,?_⟩
  · have ht := ((changeL2 g h g' he q).continuous.tendsto u).comp ha
    simpa only [Function.comp_def,changeL2_apply] using ht
  filter_upwards [(volume_ac g g').ae_le hx] with x hAx
  refine ⟨?_,fun i ↦ ?_⟩
  · have ht := ((changeFibre g h g' n q x).continuous_of_finiteDimensional.tendsto _).comp hAx.1
    simpa only [Function.comp_def,changeFibre_apply] using ht
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (ratio_pos g g' x))]
  refine le_trans ?_ (hAx.2 i)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt (ratio_pos g g' x).le,mul_comm]
  have hu := formula_185 g h g' he x (atFibre g h n q x (a i))
  rwa [changeFibre_apply] at hu

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
