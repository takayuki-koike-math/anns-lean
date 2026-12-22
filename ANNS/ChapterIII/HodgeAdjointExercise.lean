module

public import ANNS.ChapterIII.FormalAdjointUniqueness

/-! # ANNS III.2.105. Characterization and uniqueness of the three adjoints by the formulas in the mini-exercise -/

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

/-- The last identity is a pointwise adjoint statement, independent of integration. -/
def IsLambda (g : Fundamental.Metric b) (h : P.Metric)
    (B : Module.End ℂ (P.MixedForm U)) : Prop :=
  ∀ u v : P.MixedForm U,∀ a : P.Inside U,∀ z : a.val.domain,
    pointPair g h (B u) v a z = pointPair g h u ((omegaForm g P U).wedge v) a z

theorem lambda_iff (B : Module.End ℂ (P.MixedForm U)) :
    IsLambda g h B ↔ B = (unstarE g P U).comp ((wedgeE g P U).comp (starE g P U)) := by
  have he : (unstarE g P U).comp ((wedgeE g P U).comp (starE g P U)) = lowerE g P U := by
    apply LinearMap.ext
    intro u
    rw [lambda_eq,← wedge_eq]
    rfl
  rw [he]
  refine ⟨fun hb ↦ LinearMap.ext fun u ↦ ?_,fun e ↦ ?_⟩
  · rw [lambda_eq]
    exact lambda_unique g h (hb u)
  · rw [e]
    exact lambda_adjoint g h

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

/-- ANNS v1.2, Mini-Exercise III.2.105. All three adjoints are characterized
by their pairings, hence exist and are unique. No completeness of g, Kähler
hypothesis or Hilbert-space domain is used. -/
theorem mini_2_105 :
    (∀ B, Formal g h (anti P ⊤) B ↔
      B = (starE g P ⊤).comp ((hol h ⊤).comp (starE g P ⊤))) ∧
    (∀ B, Formal g h (hol h ⊤) B ↔
      B = (starE g P ⊤).comp ((anti P ⊤).comp (starE g P ⊤))) ∧
    (∀ B, IsLambda g h B ↔
      B = (unstarE g P ⊤).comp ((wedgeE g P ⊤).comp (starE g P ⊤))) := by
  refine ⟨fun B ↦ ⟨fun hb ↦ Formal.unique g h hb (anti_formal g h),?_⟩,
    fun B ↦ ⟨fun hb ↦ Formal.unique g h hb (hol_formal g h),?_⟩,lambda_iff g h⟩
  · rintro rfl
    exact anti_formal g h
  · rintro rfl
    exact hol_formal g h

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
