module

public import Oka.SubspaceKernel

/-! Global sections on the closed analytic subspace are the quotient by the saturated product, linearly over the ambient global ring. -/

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
variable (H : IsStein B) (h : AnalyticSubset B E) (hs : Coherent S (SheafOfModules.unit S))
variable (k : Coherent S M)

abbrev scalarsOnSections (M : SheafOfModules.{0} S) (E : Set Y) :
    Module (Coeff S ⊤) (Sec (sheaf D c M E) ⊤) :=
  Module.compHom (Sec (sheaf D c M E) ⊤) (scalar D E ⊤)

def quotient :
    let _ := scalarsOnSections D c M E
    ((Sec M ⊤) ⧸ relations D M E) ≃ₗ[Coeff S ⊤] (Sec (sheaf D c M E) ⊤) :=
  let _ := scalarsOnSections D c M E
  (Submodule.quotEquivOfEq _ _ (kernel_eq_global D c H h hs k).symm).trans
    ((action (unit D c M E) ⊤).quotKerEquivOfSurjective (extend D c H h k))

theorem quotient_mk (s : Sec M ⊤) :
    quotient D c H h hs k (Submodule.Quotient.mk s) = restrict D c E s := by
  let _ := scalarsOnSections D c M E
  rw [quotient,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl
end Oka.Grauert.Restriction
