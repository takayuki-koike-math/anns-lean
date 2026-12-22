module

public import ANNS.ChapterIII.CurrentFormGluing
public import ANNS.ChapterIII.DolbeaultSheaf

/-! # ANNS III.2.114. The current sheaf and the natural inclusion of smooth forms -/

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

variable (P)

def currentPresheaf (p q : ℕ) : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (P.CurrentForm U.unop p q)
  map f := ModuleCat.ofHom (P.restrictCurrent p q f.unop.le)
  map_id _ := by ext v; rfl
  map_comp _ _ := by ext v; rfl

theorem current_isSheaf (p q : ℕ) : (P.currentPresheaf p q).IsSheaf := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q v hv
  change ∀ i, P.CurrentForm (Q i) p q at v
  exact Display.glue Q v hv

def currentSheaf (p q : ℕ) : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X) :=
  ⟨P.currentPresheaf p q,P.current_isSheaf p q⟩

def currentDolbeault (p q : ℕ) : P.currentSheaf p q ⟶ P.currentSheaf p (q+1) :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (P.currentDbar U.unop p q)
     naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦
       (P.currentDbar_restrict f.unop.le v).symm) }⟩

theorem currentDolbeault_square (p q : ℕ) :
    P.currentDolbeault p q ≫ P.currentDolbeault p (q+1) = 0 := by
  ext U v
  exact P.currentDbar_square v

def includeForms (p q : ℕ) : P.formSheaf p q ⟶ P.currentSheaf p q :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (P.embedForm U.unop p q)
     naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦
       (P.embedForm_restrict f.unop.le v).symm) }⟩

theorem includeForms_d (p q : ℕ) :
    P.includeForms p q ≫ P.currentDolbeault p q =
      P.dolbeault p q ≫ P.includeForms p (q+1) := by
  ext U v
  exact P.embedForm_dbar v

instance includeForms_mono (p q : ℕ) : Mono (P.includeForms p q) := by
  constructor
  intro M f g h
  ext U v
  exact P.embedForm_injective U.unop p q (congrArg (fun w ↦
    (w : M ⟶ P.currentSheaf p q).hom.app U v) h)

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
