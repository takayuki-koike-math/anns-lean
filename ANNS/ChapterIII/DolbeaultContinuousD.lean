module

public import ANNS.ChapterIII.DolbeaultSmoothRead

/-! # ANNS III.2.115. Continuity of the Dolbeault operator for the Fréchet topology -/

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


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open Bidegree.FiberHodge

def diff : C.Global p q →ₗ[ℂ] C.Global p (q+1) :=
  (C.readForm p (q+1)).symm.toLinearMap.comp
    ((P.dbar ⊤ p q).comp (C.readForm p q).toLinearMap)

theorem diff_point (v : C.Global p q) (a : P.Display) (ha : x ∈ a.base) (i : Fin r)
    (d : Alg a.dim →ₗ[ℂ] ℂ) :
    d (Form.point (C.readForm p (q+1) (C.diff p q v)) a x i) =
      ∑ j, (Holomorphic.dbar (V := a.domain) (openCompactCover a.domain.isOpen)
        (openCompactCover_locally a.domain.isOpen)
        (C.smoothRead p q a i (afterLetter d .anti j) v) j).val (a.e x) := by
  rw [Form.point_eq _ _ le_top ha]
  change d (evaluate a.domain (a.e x) (onForms a.domain .anti
    ((C.readForm p q v).val ⟨a,le_top⟩ i))) = _
  rw [apply_derived]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partial_anti _ _ (a.to_domain ha),Holomorphic.dbar_apply _ _ _ _ (a.to_domain ha)]
  rfl

theorem diff_continuous : Continuous (C.diff p q) := by
  apply C.continuous_of_points
  intro a x ha i d
  simp only [C.diff_point p q _ a ha]
  apply continuous_finsetSum
  intro j _
  exact (evaluation a.domain.isOpen (openCompactCover a.domain.isOpen) _ (a.to_domain ha)
    ).continuous.comp ((continuous_apply j).comp
      ((Holomorphic.dbar (V := a.domain) (openCompactCover a.domain.isOpen)
        (openCompactCover_locally a.domain.isOpen)).continuous.comp
          (C.smoothRead_continuous p q a i (afterLetter d .anti j))))

def differential : C.Global p q →L[ℂ] C.Global p (q+1) :=
  ⟨C.diff p q,C.diff_continuous p q⟩

theorem differential_sq :
    (C.differential p (q+1)).comp (C.differential p q) = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  exact P.dbar_square (C.readForm p q v)

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
