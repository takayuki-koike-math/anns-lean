module

public import Oka.RestrictionOutput

/-! The descended morphism respects addition, scalars and restriction maps. Its composite with the unit is the given morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {K : SheafOfModules.{0} (B.induced E).R} (w : M ⟶ push (map D E) K)

theorem output_add (s t : Sec (sheaf D c M E) P) :
    output D c w (s+t) = output D c w s + output D c w t := by
  apply germ_ext (inducedScalars D c E)
  intro x
  rw [ComplexStalk.at_add,output_germ D c w _ x,output_germ D c w s x,
    output_germ D c w t x,map_add,map_add]

theorem output_smul (a : Coeff (B.induced E).R P) (s : Sec (sheaf D c M E) P) :
    output D c w (a • s) = a • output D c w s := by
  apply germ_ext (inducedScalars D c E)
  intro x
  rw [output_germ D c w _ x,value_smul,← act_germ,output_germ D c w s x]
  exact descend_smul D c w x.val (germ (B.induced E).R x.property a) _

theorem output_res (i : Q ≤ P) (s : Sec (sheaf D c M E) P) :
    output D c w (rst _ i s) = rst K i (output D c w s) := by
  apply germ_ext (inducedScalars D c E)
  intro x
  rw [output_germ D c w _ x,value_res,ComplexStalk.at_res,
    output_germ D c w _ (⟨x.val,i x.property⟩ : P)]

def factor : sheaf D c M E ⟶ K where
  val := {
    app := fun P => ModuleCat.ofHom (X := Sec (sheaf D c M E) P.unop) (Y := Sec K P.unop)
      { toFun := output D c w
        map_add' := output_add D c w
        map_smul' := output_smul D c w }
    naturality := by
      intro U V i
      apply ModuleCat.hom_ext
      ext x
      exact output_res D c w i.unop.le x
  }

theorem fac : unit D c M E ≫ (direct (map D E)).map (factor D c w) = w := by
  ext U x
  exact output_restrict D c w x
end Oka.Grauert.Restriction
