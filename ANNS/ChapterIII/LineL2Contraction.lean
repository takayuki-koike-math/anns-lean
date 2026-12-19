module

public import ANNS.ChapterIII.LineMetricPointNorm
public import ANNS.ChapterIII.TopHilbertEmbedding

/-! # ANNS III.2.113. Contractive maps from a heavier metric to a lighter metric -/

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

variable {h k l} (e : Lighter h k)

theorem embed_lighter (e : Lighter h k) (v : Tests P p q) :
    ‖embed g h p q v‖ ≤ ‖embed g k p q v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← embed_integral,← embed_integral]
  refine integral_mono (point_integrable g h (Or.inl (test_compact v))).re
    (point_integrable g k (Or.inl (test_compact v))).re (fun x ↦ ?_)
  exact (atFibre_norm_sq g h v x).symm.trans_le
    ((lighter_test_norm g e v x).trans_eq (atFibre_norm_sq g k v x))

theorem extends_lighter (e : Lighter h k) (p q : ℕ) :
    ∃ T : L2Forms g k p q →L[ℂ] L2Forms g h p q,
      (∀ v,T (embed g k p q v) = embed g h p q v) ∧ ∀ w,‖T w‖ ≤ ‖w‖ :=
  extends_contraction (D := Tests P p q) (E := L2Forms g k p q) (F := L2Forms g h p q)
    (embed g k p q) (embed g h p q) (embed_dense g k p q) (embed_lighter g e)

def lowerL2 (e : Lighter h k) (p q : ℕ) : L2Forms g k p q →L[ℂ] L2Forms g h p q :=
  (extends_lighter g e p q).choose

theorem lowerL2_apply (v : Tests P p q) :
    lowerL2 g e p q (embed g k p q v) = embed g h p q v :=
  (extends_lighter g e p q).choose_spec.1 v

theorem norm_lowerL2 (v : L2Forms g k p q) :
    ‖lowerL2 g e p q v‖ ≤ ‖v‖ :=
  (extends_lighter g e p q).choose_spec.2 v

theorem lowerL2_trans (d : Lighter k l) (v : L2Forms g l p q) :
    lowerL2 g e p q (lowerL2 g d p q v) = lowerL2 g (e.trans d) p q v := by
  refine (embed_dense g l p q).induction ?_ ?_ v
  · rintro _ ⟨w,rfl⟩
    rw [lowerL2_apply,lowerL2_apply,lowerL2_apply]
  · exact isClosed_eq ((lowerL2 g e p q).continuous.comp (lowerL2 g d p q).continuous)
      (lowerL2 g (e.trans d) p q).continuous

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
