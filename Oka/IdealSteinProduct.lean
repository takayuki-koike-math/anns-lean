module

public import Oka.IdealSteinCorrespondence

/-! Under the Stein correspondence a product or power of ideal systems corresponds to the saturation of the product or power of their global ideals. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk SiteSections _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

theorem ext_product (K L : Ideal (Coeff S ⊤)) :
    let _ := Adic.ring D
    AnalyticSets.ext (K * L) = product D (AnalyticSets.ext K) (AnalyticSets.ext L) := by
  let _ := Adic.ring D
  funext y
  let _ := StalkRing.ring D y
  exact Ideal.map_mul (StalkRing.global S y) K L

theorem ext_power (K : Ideal (Coeff S ⊤)) (n : ℕ) :
    let _ := Adic.ring D
    AnalyticSets.ext (K ^ n) = power D (AnalyticSets.ext K) n := by
  let _ := Adic.ring D
  funext y
  let _ := StalkRing.ring D y
  exact Ideal.map_pow (StalkRing.global S y) K n

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hr : Coherent S (SheafOfModules.unit S))

include H hr c

theorem Local.sections_product (h : Local P) (k : Local Q) :
    let _ := Adic.ring D
    sections (IdealFamily.product D P Q) = AnalyticSets.sat (sections P * sections Q) := by
  let _ := Adic.ring D
  dsimp only
  rw [← sections_ext D c (Convexity.atlas_of_stein H) hr,ext_product D,h.extend D c H hr,
    k.extend D c H hr]

theorem Local.sections_power (h : Local P) (n : ℕ) :
    let _ := Adic.ring D
    sections (power D P n) = AnalyticSets.sat (sections P ^ n) := by
  let _ := Adic.ring D
  dsimp only
  rw [← sections_ext D c (Convexity.atlas_of_stein H) hr,ext_power D,h.extend D c H hr]
end Oka.Grauert.IdealFamily
