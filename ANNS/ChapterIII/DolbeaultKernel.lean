module

public import ANNS.ChapterIII.DolbeaultInclusion

/-! # ANNS III.2.17. The universal property of the sheaf kernel. -/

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

theorem lift_comp {M : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
    (f : M ⟶ P.formSheaf p 0) (h : f ≫ P.dolbeault p 0 = 0) :
    C.lift f h ≫ C.inclusion = f := by
  ext U v
  exact C.liftAt_apply f h U v

theorem lift_unique {M : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}
    (f : M ⟶ P.formSheaf p 0) (h : f ≫ P.dolbeault p 0 = 0)
    (g : M ⟶ Q.sectionSheaf) (he : g ≫ C.inclusion = f) :
    g = C.lift f h := by
  ext U v
  apply C.toForm_injective U.unop
  exact (congrArg (fun w : M ⟶ P.formSheaf p 0 ↦ w.hom.app U v) he).trans
    (C.liftAt_apply f h U v).symm

def isKernel : IsLimit (KernelFork.ofι C.inclusion C.inclusion_zero) :=
  KernelFork.IsLimit.ofι _ _ (fun f h ↦ C.lift f h)
    (fun f h ↦ C.lift_comp f h) (fun f h g he ↦ C.lift_unique f h g he)

def kernelIso : Q.sectionSheaf ≅ kernel (P.dolbeault p 0) :=
  C.isKernel.conePointUniqueUpToIso (limit.isLimit _)

theorem kernelIso_ι : C.kernelIso.hom ≫ kernel.ι (P.dolbeault p 0) = C.inclusion :=
  C.isKernel.conePointUniqueUpToIso_hom_comp (limit.isLimit _) WalkingParallelPair.zero

end Encoding

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
