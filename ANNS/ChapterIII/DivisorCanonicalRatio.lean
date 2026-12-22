module

public import ANNS.ChapterIII.DivisorMeromorphicValue

/-! # ANNS III.2.139–140. The fraction read by (165) and the coefficient used for the norm -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open AnalyticGeometry AnalyticGeometry.Integration.Lelong
open Plurisubharmonic Plurisubharmonic.Poles Plurisubharmonic.Representation
open MeasureTheory
open scoped ContDiff Manifold ComplexOrder ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℂ}

open HolBundle HolBundle.Presentation
open KodairaEmbedding (Global ev evalFrame eval_good eval_zero_iff)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {L : HolBundle.Object A 1}
    (s : Global L) (h : L.data.Metric) (a b : L.data.Display) {x : X}

open Cartier Cartier.Twist Fractions
open Descent.Frame (sec resM)
variable {J E F : Cartier.Divisor A.object} {U : Opens X}

variable (hE : Effective E) (hF : Effective F) (eq : E / F = J)


open PairFrame
variable (hD : (bundle A J).data.Metric) (u : PairFrame E F)

theorem canonical_ratio :
    readMeromorphic (u.toEquation eq).defines (Fractions.res le_top (sigma J)) =
      (resUnit (show u.domain ≤ u.num.domain from inf_le_left)
          (liftUnit (coefficient_regular hE u.num.defines)) /
        resUnit (show u.domain ≤ u.den.domain from inf_le_right)
          (liftUnit (coefficient_regular hF u.den.defines))).val := by
  rw [formula_165,coefficient_unit,coefficient_unit]
  rfl

theorem canonical_read (hx : x ∈ u.domain) :
    readD (u.toEquation eq) x (meromorphicSection hE hF eq x) =
      A.object.value (U:=u.num.domain) ⟨x,hx.1⟩ (coefficient hE u.num.defines) /
      A.object.value (U:=u.den.domain) ⟨x,hx.2⟩ (coefficient hF u.den.defines) := by
  rw [meromorphic_read hE hF eq u hx]
  exact congrArg₂ (· / ·) (section_value E hE u.num ⟨x,hx.1⟩)
    (section_value F hF u.den ⟨x,hx.2⟩)

theorem val_off [T2Space X] [SecondCountableTopology X] (v : Equation E)
    (hx : x ∈ v.domain) (hn : x ∉ Weil.support (toWeil A.manifold E)) :
    valD hE v x ≠ 0 := by
  intro he
  apply hn
  apply (support E hE x).mp
  exact (expand v hx (ev _ x (sectionD E hE))).trans
    (by change valD hE v x • basisD v x = _;rw [he,zero_smul])

theorem meromorphic_ne [T2Space X] [SecondCountableTopology X]
    (hp : x ∉ Weil.support (toWeil A.manifold E))
    (hn : x ∉ Weil.support (toWeil A.manifold F)) : meromorphicSection hE hF eq x ≠ 0 := by
  let v := PairFrame.atPoint E F x
  have hx := at_mem E F x
  intro he
  have hv := meromorphic_read hE hF eq v hx
  rw [he,readD,map_zero,Pi.zero_apply] at hv
  exact (div_ne_zero (val_off hE v.num hx.1 hp) (val_off hF v.den hx.2 hn)) hv.symm


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
