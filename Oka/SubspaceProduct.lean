module

public import Oka.SubspaceSpan

/-! Germs of arbitrary ideal multiples and Cartan generation of the ambient module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

variable (M) (y : Y)

def germMap : let _ := structureAt c M y
    Sec M ⊤ →ₛₗ[global S y] ComplexStalk.G c M y := by
  let _ := structureAt c M y
  exact {
    toFun := JetInterpolation.atPoint c M y
    map_add' := ComplexStalk.at_add c trivial
    map_smul' := fun r s => (act_germ c M trivial r s).symm
  }

include D in
theorem product (I : Ideal (Coeff S ⊤)) (P : Submodule (Coeff S ⊤) (Sec M ⊤)) :
    let _ := structureAt c M y
    Saturation.localSpan c (I • P) y = AnalyticSets.ext I y • Saturation.localSpan c P y := by
  let _ := StalkRing.ring D y
  let _ := structureAt c M y
  exact span_product (germMap c M y) I P

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (k : Coherent S M)
include D H k

theorem span_top :
    Saturation.localSpan (M := M) c ⊤ y = ⊤ := by
  let _ := structureAt c M y
  apply top_unique
  rw [← Uniformity.stein_span D c H k y]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  exact Saturation.element c (M := M) ⊤ (s := s) trivial y

theorem product_top (I : Ideal (Coeff S ⊤)) :
    let _ := structureAt c M y
    Saturation.localSpan (M := M) c (I • (⊤ : Submodule (Coeff S ⊤) (Sec M ⊤))) y =
      AnalyticSets.ext I y • (⊤ : Submodule (stalk S y) (ComplexStalk.G c M y)) := by
  let _ := structureAt c M y
  exact (product D c M y _ _).trans
    (congrArg (fun Z => AnalyticSets.ext I y • Z) (span_top D c M y H k))
end Oka.Grauert.Restriction
