module

public import Oka.SubspaceList

/-! Finite generation of the ideal alone suffices to remove saturation from the quotient formula. The global section module may have infinitely many generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

variable (H : IsStein B) (k : Coherent S M)
include H k D c

theorem product_saturated {I : Ideal (Coeff S ⊤)} (f : I.FG) :
    Saturation.Saturated (I • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤))) := by
  have t := cut_kernel D M (Adic.generators f) H k
  rw [Adic.ideal_generators] at t
  rw [← t]
  exact saturated_kernel D c (Convexity.atlas_of_stein H) k _

variable (h : AnalyticSubset B E) (hs : Coherent S (SheafOfModules.unit S))
variable (f : (zeroIdeal D E).FG)
include h hs f

theorem kernel_finite :
    LinearMap.ker (action (unit D c M E) ⊤) = vanishingProduct D M E :=
  (kernel_eq_global D c H h hs k).trans (product_saturated D c H k f)

def quotientFinite :
    let _ := scalarsOnSections D c M E
    ((Sec M ⊤) ⧸ vanishingProduct D M E) ≃ₗ[Coeff S ⊤] (Sec (sheaf D c M E) ⊤) :=
  let _ := scalarsOnSections D c M E
  (Submodule.quotEquivOfEq _ _ (kernel_finite D c H k h hs f).symm).trans
    ((action (unit D c M E) ⊤).quotKerEquivOfSurjective (extend D c H h k))

theorem quotientFinite_mk (s : Sec M ⊤) :
    quotientFinite D c H k h hs f (Submodule.Quotient.mk s) = restrict D c E s := by
  let _ := scalarsOnSections D c M E
  rw [quotientFinite,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl
end Oka.Grauert.Restriction
