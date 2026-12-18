module

public import Oka.ClosedQuotientProjection
public import Oka.PushEquations

/-! The morphism of modules from the ambient structure sheaf onto pushed quotient functions on a closed set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Restriction
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (F : ∀ y : Y, Ideal (stalk S y))
variable {U V W : Opens Y} {y : Y} {E : Set Y}
variable {P Q L : Opens E} {p : E} {I J : Type}

abbrev directStructure (E : Set Y) :=
  push (projection D F E) (SheafOfModules.unit (sheaf D F E))

def structureMap (E : Set Y) : SheafOfModules.unit S ⟶ directStructure D F E where
  val := {
    app := fun U => ModuleCat.ofHom
      (X := Sec (SheafOfModules.unit S) U.unop) (Y := Sec (directStructure D F E) U.unop)
      { toFun := project D F E U.unop
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun a x => map_mul (project D F E U.unop) a x }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact project_res D F E i.unop.le a }

theorem image_action (E : Set Y) (a : Coeff S U) :
    ringUp (projection D F E) U (action (structureMap D F E) U a) = project D F E U a := rfl

theorem project_lifts (k : IsClosed E) (a : Coeff (sheaf D F E) (Restriction.cut E U)) (hy : y ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U), y ∈ V ∧ ∃ b : Coeff S V,
      project D F E V b = ρ (sheaf D F E) (cut_le E i) a := by
  by_cases t : y ∈ E
  · obtain ⟨V,hv,i,j,b,e⟩ := local_project D F a (show (⟨y,t⟩ : E) ∈ Restriction.cut E U from hy) hy
    exact ⟨V,i,hv,b,e.symm⟩
  let V := U ⊓ (⟨Eᶜ,k.isOpen_compl⟩ : Opens Y)
  refine ⟨V,inf_le_left,⟨hy,t⟩,0,ext D F fun x => ?_⟩
  exact False.elim (x.property.2 x.val.property)

theorem structure_epi (k : IsClosed E) : Epi (structureMap D F E) := by
  apply epi_of_lifts
  intro U a y hy
  exact project_lifts D F k a hy
end Oka.Grauert.ClosedQuotient
