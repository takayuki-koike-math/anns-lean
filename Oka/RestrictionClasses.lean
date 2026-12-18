module

public import Oka.RestrictionComparison
public import Oka.CohomologyLinearMaps
public import Oka.GenerationDerived

/-! The natural restriction of cohomology classes is an isomorphism on modules carried by the closed induced subspace. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Serre
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] (h : IsClosed E) (M) (q : ℕ)

def classes :
    let _ := complexModule c M q
    let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
    (under M).H q →ₗ[ℂ] (under (sheaf D c M E)).H q := by
  let _ := complexModule c M q
  let _ := complexModule c (push (map D E) (sheaf D c M E)) q
  let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
  exact (cohomology D c h (sheaf D c M E) q).symm.toLinearMap.comp
    (linearMap c q (unit D c M E))

theorem classes_apply (x : (under M).H q) :
    cohomology D c h (sheaf D c M E) q (classes D c M h q x) =
      linearMap c q (unit D c M E) x :=
  (cohomology D c h (sheaf D c M E) q).apply_symm_apply _

theorem classes_bijective (t : Supported D c M E) :
    Function.Bijective (classes D c M h q) := by
  have := (unit_iso_iff D c M h).2 t
  exact (cohomology D c h (sheaf D c M E) q).symm.bijective.comp
    (linearIso c q (asIso (unit D c M E))).bijective

def recover (t : Supported D c M E) :
    let _ := complexModule c M q
    let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
    (under M).H q ≃ₗ[ℂ] (under (sheaf D c M E)).H q :=
  let _ := complexModule c M q
  let _ := complexModule (inducedScalars D c E) (sheaf D c M E) q
  LinearEquiv.ofBijective _ (classes_bijective D c M h q t)
end Oka.Grauert.Restriction

