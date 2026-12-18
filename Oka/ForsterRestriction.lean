module

public import Oka.ForsterTrace
public import Oka.GermFamilyGlue

/-! Scalar multiplication and residue formulae for the restriction homomorphism from the Banach algebra. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace AnalyticSpace.Coordinates SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {V W : Opens (Coordinates.space I)} {U : Opens X}

namespace Patch

variable (P : Patch U V)

def coeff : B V →+* Coeff X.R U := P.res.comp (bounded V)

def atPoint (x : U) : B V →+* X.LocalRing x.val :=
  (StalkRing.germ X.R x.property).comp P.coeff

theorem at_eq (x : U) (b : B V) :
    P.atPoint x b = P.stalk x (StalkRing.germ (O I).R (P.into x) (bounded V b)) :=
  P.res_germ _ x

theorem at_scalar (x : U) (z : ℂ) :
    P.atPoint x (algebraMap ℂ (B V) z) = X.scalarAt x.val z := by
  rw [P.at_eq,bounded_scalar,const,RingHom.comp_apply,StalkRing.restrict]
  exact P.scalar x z

theorem coeff_scalar (z : ℂ) :
    P.coeff (algebraMap ℂ (B V) z) = ρ X.R le_top (X.scalars z) := by
  apply GermFamily.germ_ext
  intro x
  rw [StalkRing.restrict]
  exact P.at_scalar x z

theorem eval (x : U) (b : B V) :
    X.residue x.val (P.atPoint x b) = b.val (loc (P.image x)) := by
  rw [P.at_eq,P.value]
  exact (StalkRing.eval_germ (Coordinates.space I).T (P.into x) _).trans
    (bounded_loc b (P.image x))

end Patch
end Oka.Grauert.Forster
