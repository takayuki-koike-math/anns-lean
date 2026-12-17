module

public import ANNS.ChapterIII.FormGluing

/-! # ANNS III.2.17. The sheaf of (p,q)-forms and its square-zero differential in complex vector spaces. -/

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

def formPresheaf (p q : ℕ) : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of X) where
  obj U := ModuleCat.of ℂ (P.Form U.unop p q)
  map f := ModuleCat.ofHom (P.restrictForm p q f.unop.le)
  map_id _ := by ext v; rfl
  map_comp _ _ := by ext v; rfl

theorem form_isSheaf (p q : ℕ) : (P.formPresheaf p q).IsSheaf := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q v hv
  change ∀ i, P.Form (Q i) p q at v
  exact Form.glue Q v hv

def formSheaf (p q : ℕ) : TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of X) :=
  ⟨P.formPresheaf p q,P.form_isSheaf p q⟩

def dolbeault (p q : ℕ) : P.formSheaf p q ⟶ P.formSheaf p (q+1) :=
  ⟨{ app := fun U ↦ ModuleCat.ofHom (P.dbar U.unop p q)
     naturality := fun _ _ f ↦ ModuleCat.hom_ext (LinearMap.ext fun v ↦
       (P.dbar_restrict f.unop.le v).symm) }⟩

theorem dolbeault_square (p q : ℕ) :
    P.dolbeault p q ≫ P.dolbeault p (q+1) = 0 := by
  ext U v
  exact P.dbar_square v

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
