module

public import ANNS.ChapterIII.KernelReconstruction

/-! # ANNS III.2.17. The inclusion in smooth forms is natural and its image is exactly the kernel. -/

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

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)

namespace Encoding

variable {P Q} (C : P.Encoding Q p)

open ANNS.ChapterII.Ringed.Descent.Frame

def toForm (U : Opens X) : Q.HolSections U →ₗ[ℂ] P.Form U p 0 :=
  (LinearMap.ker (P.dbar U p 0)).subtype.comp (C.kernelEquiv U).toLinearMap

theorem toForm_apply (u : Q.HolSections U) (a : P.Display)
    (hx : x ∈ a.base) (hu : x ∈ U) (i : Fin r) :
    Form.point (C.toForm U u) a x i = C.read a x (u.val ⟨x,hu⟩) i :=
  C.realize_apply u a hx hu i

theorem toForm_injective (U : Opens X) : Function.Injective (C.toForm U) :=
  Subtype.val_injective.comp (C.kernelEquiv U).injective

theorem natural (k : T ≤ U) (u : Q.HolSections U) :
    C.toForm T (Q.resHol k u) = P.restrictForm p 0 k (C.toForm U u) := by
  apply Form.point_ext
  intro a x ha ht i
  rw [Form.point_restrict _ _ k ha ht,C.toForm_apply _ a ha ht,C.toForm_apply _ a ha (k ht)]
  rfl

theorem image (U : Opens X) :
    LinearMap.range (C.toForm U) = LinearMap.ker (P.dbar U p 0) := by
  ext v
  refine ⟨?_,fun h ↦ ⟨(C.kernelEquiv U).symm ⟨v,h⟩,?_⟩⟩
  · rintro ⟨w,rfl⟩
    exact (C.kernelEquiv U w).property
  exact congrArg Subtype.val ((C.kernelEquiv U).apply_symm_apply ⟨v,h⟩)

def sections (U : Opens X) : sec Q.sheaf U ≃+ P.Kernel U p :=
  (Q.fromSheaf U).trans (C.kernelEquiv U).toAddEquiv

theorem sections_restrict (k : T ≤ U) (u : sec Q.sheaf U) :
    (C.sections T (Q.predicate.restrict k u)).val =
      P.restrictForm p 0 k (C.sections U u).val :=
  C.natural k (Q.fromSheaf U u)

end Encoding

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
