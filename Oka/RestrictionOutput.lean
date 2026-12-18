module

public import Oka.RestrictionGlue

/-! Descent on sections of the restricted sheaf, by gluing the images of their local representatives. -/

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

theorem exists_output (s : Sec (sheaf D c M E) P) :
    ∃ t : Sec K P, ∀ x : P, ComplexStalk.germ (inducedScalars D c E) K x.property t =
      descend D c w x.val (value D c x s) := by
  refine (Restriction.glue (inducedScalars D c E) (M := K)
    (U := P) (fun x => descend D c w x.val (value D c x s)) ?_).exists
  intro y
  obtain ⟨L,i,l,U,k,t,e⟩ := local_rep D c s y.property
  refine ⟨L,i,l,rst K k (applySection D w t),fun x => ?_⟩
  rw [ComplexStalk.at_res,← value_res D c i x,e,value_res,value_restrict]
  exact (descend_germ D c w (p := x.val) (k x.property) t).symm

def output (s : Sec (sheaf D c M E) P) : Sec K P := (exists_output D c w s).choose

theorem output_germ (s : Sec (sheaf D c M E) P) (x : P) :
    ComplexStalk.germ (inducedScalars D c E) K x.property (output D c w s) =
      descend D c w x.val (value D c x s) :=
  (exists_output D c w s).choose_spec x

theorem output_restrict (s : Sec M U) :
    output D c w (restrict D c E s) = applySection D w s := by
  apply germ_ext (inducedScalars D c E)
  intro x
  rw [output_germ D c w _ x,value_restrict]
  exact descend_germ D c w x.property s
end Oka.Grauert.Restriction
