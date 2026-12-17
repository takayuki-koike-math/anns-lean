module

public import ANNS.ChapterIII.KernelNaturality
public import ANNS.ChapterIII.SectionVectorSheaf

/-! # ANNS III.2.17. The comparison at the sheaf level and its sectionwise factorization. -/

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

def inclusion : Q.sectionSheaf ⟶ P.formSheaf p 0 :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (C.toForm U.unop)
     naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext (C.natural f.unop.le)) }⟩

theorem inclusion_zero : C.inclusion ≫ P.dolbeault p 0 = 0 := by
  ext U v
  exact (C.kernelEquiv U.unop v).property

variable {M : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X)}

def liftAt (f : M ⟶ P.formSheaf p 0) (h : f ≫ P.dolbeault p 0 = 0)
    (U : (Opens X)ᵒᵖ) : M.obj.obj U ⟶ Q.sectionSheaf.obj.obj U :=
  ModuleCat.ofHom ((C.kernelEquiv U.unop).symm.toLinearMap.comp
    ((f.hom.app U).hom.codRestrict (LinearMap.ker (P.dbar U.unop p 0)) fun v ↦
      congrArg (fun g : M ⟶ P.formSheaf p 1 ↦ g.hom.app U v) h))

theorem liftAt_apply (f : M ⟶ P.formSheaf p 0) (h : f ≫ P.dolbeault p 0 = 0)
    (U : (Opens X)ᵒᵖ) (v : M.obj.obj U) :
    C.toForm U.unop (C.liftAt f h U v) = f.hom.app U v :=
  congrArg Subtype.val ((C.kernelEquiv U.unop).apply_symm_apply
    ⟨f.hom.app U v,congrArg (fun g : M ⟶ P.formSheaf p 1 ↦ g.hom.app U v) h⟩)

def lift (f : M ⟶ P.formSheaf p 0) (h : f ≫ P.dolbeault p 0 = 0) :
    M ⟶ Q.sectionSheaf :=
  ⟨{ app := C.liftAt f h
     naturality := by
       intro T U i
       ext v
       apply C.toForm_injective U.unop
       change C.toForm _ (C.liftAt f h U (M.obj.map i v)) =
         C.toForm _ (Q.resHol i.unop.le (C.liftAt f h T v))
       rw [C.liftAt_apply,C.natural,C.liftAt_apply]
       exact congrArg (fun g ↦ g v) (f.hom.naturality i) }⟩

end Encoding

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
