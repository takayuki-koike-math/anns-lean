module

public import Oka.RestrictionStalk

/-! The comparison is semilinear over the canonical quotient isomorphism, including the action of the induced local ring. -/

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

variable (M) (p)
def quotientTo : scalars D p →+* stalk (B.induced E).R p :=
  (iso D p).toRingHom

scoped instance pair : RingHomInvPair (quotientTo D p) (liftGerm D p) where
  comp_eq := RingHom.ext fun x => (iso D p).symm_apply_apply x
  comp_eq₂ := RingHom.ext fun x => (iso D p).apply_symm_apply x

scoped instance pair_symm : RingHomInvPair (liftGerm D p) (quotientTo D p) where
  comp_eq := RingHom.ext fun x => (iso D p).apply_symm_apply x
  comp_eq₂ := RingHom.ext fun x => (iso D p).symm_apply_apply x

def stalkMap :
    let _ := structureAt (inducedScalars D c E) (sheaf D c M E) p
    Value D c M p →ₛₗ[quotientTo D p]
      ComplexStalk.G (inducedScalars D c E) (sheaf D c M E) p := by
  let _ := structureAt (inducedScalars D c E) (sheaf D c M E) p
  refine { toFun := comparison D c M p, map_add' := map_add _, map_smul' := ?_ }
  intro z v
  have e := descend_smul D c (unit D c M E) p (iso D p z) v
  have l : liftGerm D p (iso D p z) = z := (iso D p).symm_apply_apply _
  rw [l] at e
  exact e

def stalkEquiv :
    let _ := structureAt (inducedScalars D c E) (sheaf D c M E) p
    Value D c M p ≃ₛₗ[quotientTo D p]
      ComplexStalk.G (inducedScalars D c E) (sheaf D c M E) p := by
  let _ := structureAt (inducedScalars D c E) (sheaf D c M E) p
  exact LinearEquiv.ofBijective (stalkMap D c M p) (comparison_bijective D c M p)

theorem stalkEquiv_apply (v : Value D c M p) :
    stalkEquiv D c M p v = comparison D c M p v := rfl
end Oka.Grauert.Restriction
