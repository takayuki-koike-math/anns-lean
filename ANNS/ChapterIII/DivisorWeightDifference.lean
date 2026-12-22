module

public import ANNS.ChapterIII.DivisorLogDomain
public import ANNS.ChapterIII.DivisorMetricCurrent

/-! # ANNS III.2.139–140. Global exact correction and difference of the two local logarithms -/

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

variable [T2Space X] [SecondCountableTopology X] (b₀ : Chart X) (hb : A.Admits b₀)

open Atlas.Potential Plurisubharmonic.PotentialCurrent
open Bidegree Bidegree.MeasureCoefficients
open scoped TensorProduct

omit [T2Space X] [SecondCountableTopology X] in
theorem dd_sub {v w : H n → ℝ} (hv : L1 Ω v) (hw : L1 Ω w) :
    dd Ω (v-w) = dd Ω v - dd Ω w := by
  apply eq_sub_iff_add_eq.mpr
  rw [dd_eq,dd_eq,dd_eq,← smul_add,← hessian_L1_add (hv.sub hw) hw,sub_add_cancel]

theorem signed_decomposition (d : (bundle A J).data.Display) :
    normalize • (signedMetric hE hF eq hD).curvature d =
      curvature hD d + dd d.domain (signedLog hE hF eq hD ∘ d.e.symm) := by
  rw [SingularMetric.curvature_decomposition,smul_add,curvature,dd_eq]
  rfl

theorem signed_weight :
    let d := inFrame eq u b₀ hb
    (signedMetric hE hF eq hD).weight d ∘ d.e.symm =ᵐ[volume.restrict (d.domain : Set _)]
      realLog (valD hE u.num ∘ d.e.symm) - realLog (valD hF u.den ∘ d.e.symm) := by
  let d := inFrame eq u b₀ hb
  filter_upwards [signed_ae hE hF eq hD u b₀ hb] with z hz
  exact (congrArg (· + hD.weight d (d.e.symm z)) hz).trans (sub_add_cancel _ _)

theorem signed_difference :
    let d := inFrame eq u b₀ hb
    normalize • (signedMetric hE hF eq hD).curvature d =
      dd d.domain (realLog (valD hE u.num ∘ d.e.symm)) -
      dd d.domain (realLog (valD hF u.den ∘ d.e.symm)) := by
  let d := inFrame eq u b₀ hb
  have hp := regular_val hE b₀ hb (Ω:=d.domain) u.num (fun _ hz => ⟨hz.1,hz.2.2.1⟩)
  have hn := regular_val hF b₀ hb (Ω:=d.domain) u.den (fun _ hz => ⟨hz.1,hz.2.2.2⟩)
  dsimp only
  refine Eq.trans ?_ (dd_sub hp.log_L1 hn.log_L1)
  rw [dd_eq,SingularMetric.curvature]
  exact congrArg (normalize • ·) (hessian_L1_congr ((signedMetric hE hF eq hD).local_L1 d)
    (hp.log_L1.sub hn.log_L1) (signed_weight hE hF eq hD u b₀ hb))


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
