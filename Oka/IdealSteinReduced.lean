module

public import Oka.IdealSteinRadical
public import Oka.AnalyticSetsRadical

/-! Saturation of sections, and detection of reduced ideals by their sections on a Stein space. -/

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
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (H : IsStein B) (hr : Coherent S (SheafOfModules.unit S))

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include c in
theorem sections_saturated (P : Ideals S) :
    AnalyticSets.sat (sections P) = sections P := by
  rw [← values c]
  exact Saturation.saturated_values (idealSheaf c P)

include H hr c

theorem Local.global_zeros (h : Local P) : AnalyticSets.zeros D (sections P) = zeros P := by
  rw [← IdealFamily.global_zeros D (Convexity.atlas_of_stein H),h.extend D c H hr]

theorem Local.radical_iff (h : Local P) :
    let _ := Adic.ring D
    (sections P).IsRadical ↔ radical D P = P := by
  let _ := Adic.ring D
  let b := Convexity.atlas_of_stein H
  dsimp only
  have e : (sections P).IsRadical ↔ sections P = zeroIdeal D (zeros P) := by
    rw [← h.global_zeros D c H hr]
    exact (show (sections P).IsRadical ↔ (sections P).IsRadical ∧
        AnalyticSets.sat (sections P) = sections P from
      ⟨fun t => ⟨t,sections_saturated c P⟩,And.left⟩).trans
      (AnalyticSets.fixed_ideal D b c (sections P) hr H).symm
  rw [e,h.radical_eq D b,← sections_along]
  constructor
  · intro eq
    have l := IdealFamily.analytic D b (h.analytic D b)
    exact (l.extend D c H hr).symm.trans
      ((congrArg AnalyticSets.ext eq.symm).trans (h.extend D c H hr))
  · exact fun eq => congrArg sections eq.symm
end Oka.Grauert.IdealFamily
