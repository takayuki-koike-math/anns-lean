module

public import ANNS.ChapterIII.LocalToGlobalPrimitive
public import ANNS.ChapterIII.DolbeaultCurrentSheaf

/-! # ANNS III.2.118. Absence of a degree-one obstruction for form and current primitives -/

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


open LocalDolbeault
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
set_option maxHeartbeats 2100000

namespace Dolbeault
variable (P)

open ANNS.NonnegativeCohomology

namespace ScalarForms

namespace FirstVanishing

open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (ComplexTangent.H s) W)] {Q : Presentation A W s}
variable {P} (C : P.Encoding Q p)

abbrev forgetLin (X : Type) [TopologicalSpace X] :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})

abbrev sectionsAb (Q : Presentation A W s) : AbSheaf (TopCat.of X) :=
  (SheafOfModules.toSheaf _).obj Q.sheaf

def intoSmooth : sectionsAb Q ⟶ (forgetLin X).obj (P.formSheaf p 0) :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom
       ((LinearMap.ker (P.dbar U.unop p 0)).subtype.toAddMonoidHom.comp (C.sections U.unop).toAddMonoidHom)
     naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ (C.sections_restrict f.unop.le) }⟩

instance intoSmooth_mono : Mono (intoSmooth C) := by
  constructor
  intro M f g h
  ext U v
  apply (C.sections U.unop).injective
  apply Subtype.ext
  exact congrArg (fun t : M ⟶ (forgetLin X).obj (P.formSheaf p 0) ↦ t.hom.app U v) h

include C in
theorem solve_smooth (h : Subsingleton (Hs (sectionsAb Q) 1)) (v : P.Form ⊤ p 1)
    (hv : P.dbar ⊤ p 1 v = 0) : ∃ u, P.dbar ⊤ p 0 u = v := by
  refine glue (intoSmooth C) ((forgetLin X).map (P.dolbeault p 0)) ?_ ?_ h v ?_
  · ext U w
    exact (C.sections U.unop w).property
  · intro U w hw
    exact ⟨_,congrArg Subtype.val ((C.sections U).apply_symm_apply ⟨w,hw⟩)⟩
  intro x
  obtain ⟨T,hx,i,ht⟩ := P.lemma_2_114_smooth (show x ∈ (⊤ : Opens X) from trivial)
  exact ⟨T,hx,ht v hv⟩

def intoCurrent := intoSmooth C ≫ (forgetLin X).map (P.includeForms p 0)

instance intoCurrent_mono : Mono (intoCurrent C) := by
  constructor
  intro M f g h
  apply (cancel_mono (intoSmooth C)).mp
  ext U v
  apply P.embedForm_injective U.unop p 0
  exact congrArg (fun t : M ⟶ (forgetLin X).obj (P.currentSheaf p 0) ↦ t.hom.app U v) h

include C in
theorem solve_current (h : Subsingleton (Hs (sectionsAb Q) 1)) (v : P.CurrentForm ⊤ p 1)
    (hv : P.currentDbar ⊤ p 1 v = 0) : ∃ u, P.currentDbar ⊤ p 0 u = v := by
  refine glue (intoCurrent C) ((forgetLin X).map (P.currentDolbeault p 0)) ?_ ?_ h v ?_
  · ext U w
    exact (P.embedForm_dbar (C.sections U.unop w).val).trans
      ((congrArg (P.embedForm U.unop p 1) (C.sections U.unop w).property).trans (map_zero _))
  · intro U w hw
    obtain ⟨u,⟨hu,eu⟩,_⟩ := P.current_kernel_zero w hw
    exact ⟨_,(congrArg (fun z : P.Kernel U p ↦ P.embedForm U p 0 z.val)
      ((C.sections U).apply_symm_apply ⟨u,hu⟩)).trans eu⟩
  intro x
  obtain ⟨T,hx,i,ht⟩ := P.lemma_2_114 (show x ∈ (⊤ : Opens X) from trivial)
  exact ⟨T,hx,ht v hv⟩

end FirstVanishing

end ScalarForms

end Dolbeault

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
