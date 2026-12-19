module

public import ANNS.ChapterIII.LineFibreChange
public import ANNS.ChapterIII.LineL2Contraction
public import ANNS.ChapterIII.SectionsUnderChange

/-! # ANNS III.2.113. Lowering the metric preserves the represented section and scales its squared norm -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {h k} (e : Lighter h k)

theorem lowerL2_section (u : L2Forms g k p q) :
    ∀ᵐ x ∂dV g,sectionOf g h (lowerL2 g e p q u) x =
      lineFibre g k h p q x (sectionOf g k u x) := by
  suffices ht : Represents g h (lowerL2 g e p q u)
      (fun x ↦ lineFibre g k h p q x (sectionOf g k u x)) from
    (represents_eq_iff g h (sectionOf_rep g h _) ht).mp rfl
  obtain ⟨a,B,hB,ha,hx⟩ := sectionOf_rep g k u
  refine ⟨a,B,hB,?_,?_⟩
  · have ht := ((lowerL2 g e p q).continuous.tendsto u).comp ha
    simpa only [Function.comp_def,lowerL2_apply] using ht
  filter_upwards [hx] with x hAx
  refine ⟨?_,fun i ↦ ?_⟩
  · have ht := ((lineFibre g k h p q x).continuous_of_finiteDimensional.tendsto _).comp hAx.1
    simpa only [Function.comp_def,lineFibre_apply] using ht
  exact (le_of_sq_le_sq (lighter_test_norm g e (a i) x) (norm_nonneg _)).trans (hAx.2 i)

theorem lowerL2_density (u : L2Forms g k p q) :
    ∀ᵐ x ∂dV g, ‖sectionOf g h (lowerL2 g e p q u) x‖ ^ 2 =
      k.ratio h x * ‖sectionOf g k u x‖ ^ 2 := by
  filter_upwards [lowerL2_section g e u] with x hx
  rw [hx,lineFibre_norm]

theorem lowerL2_reverse_density (u : L2Forms g k p q) :
    ∀ᵐ x ∂dV g,h.ratio k x * ‖sectionOf g h (lowerL2 g e p q u) x‖ ^ 2 =
      ‖sectionOf g k u x‖ ^ 2 := by
  filter_upwards [lowerL2_density g e u] with x hx
  rw [hx,← mul_assoc,ratio_inv,one_mul]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
