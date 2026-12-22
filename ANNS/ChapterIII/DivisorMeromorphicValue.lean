module

public import ANNS.ChapterIII.DivisorSignedEquation

/-! # ANNS III.2.139–140. The global representative of the canonical meromorphic section -/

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

def meromorphicSection (x : X) : (bundle A J).V x :=
  ratio hE hF (atPoint E F x) x • basisD ((atPoint E F x).toEquation eq) x

theorem meromorphic_read (hx : x ∈ u.domain) :
    readD (u.toEquation eq) x (meromorphicSection hE hF eq x) = ratio hE hF u x := by
  let v := atPoint E F x
  let y : ↥(u.domain ⊓ v.domain) := ⟨x,hx,at_mem E F x⟩
  refine Eq.trans ?_ (ratio_change hE hF eq u v inf_le_left inf_le_right y).symm
  rw [meromorphicSection,readD,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

theorem meromorphic_value (hx : x ∈ u.domain) :
    meromorphicSection hE hF eq x = ratio hE hF u x • basisD (u.toEquation eq) x := by
  refine (expand (u.toEquation eq) hx _).trans ?_
  rw [meromorphic_read hE hF eq u hx]

def signedLog (x : X) : ℝ :=
  Real.log (hD.form x (meromorphicSection hE hF eq x) (meromorphicSection hE hF eq x)).re

def inFrame (b : Chart X) (hb : A.Admits b) :=
  (bundle A J).data.display b hb ((bundle A J).data.localFrame (u.toEquation eq))

theorem log_in_frame (b : Chart X) (hb : A.Admits b) (hx : x ∈ (inFrame eq u b hb).base)
    (hi : valD hE u.num x ≠ 0) (hj : valD hF u.den x ≠ 0) :
    signedLog hE hF eq hD x =
      Real.log (‖valD hE u.num x‖ ^ 2) - Real.log (‖valD hF u.den x‖ ^ 2) -
      hD.weight (inFrame eq u b hb) x := by
  let d := inFrame eq u b hb
  let z := meromorphicSection hE hF eq x
  have hc : d.frame.read x z 0 = ratio hE hF u x := by
    change ((bundle A J).data.localFrame (u.toEquation eq)).read x _ 0 = _
    rw [(bundle A J).data.read_localFrame (i:=u.toEquation eq) hx.2]
    exact meromorphic_read hE hF eq u hx.2
  have he : hD.form x z z = ((‖ratio hE hF u x‖ ^ 2 * hD.lengthSq d x : ℝ) : ℂ) := by
    rw [hD.pair_line d hx,Complex.ofReal_mul,Complex.ofReal_pow,Complex.mul_conj',hc]
  have hp := pow_ne_zero 2 (norm_ne_zero_iff.mpr hi)
  have hq := pow_ne_zero 2 (norm_ne_zero_iff.mpr hj)
  change Real.log (hD.form x z z).re = _
  rw [he,Complex.ofReal_re,PairFrame.ratio,norm_div,div_pow,
    Real.log_mul (div_ne_zero hp hq) (hD.lengthSq_pos d hx).ne',Real.log_div hp hq,
    Metric.weight,sub_neg_eq_add]


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
