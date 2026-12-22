module

public import ANNS.ChapterIII.DivisorMeromorphicValue

/-! # ANNS III.2.139–140. Local integrability of the signed logarithmic norm on all displays -/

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

include hb in
theorem regular_val {Ω : Opens (H b₀.dim)} (v : Equation E)
    (hs : ∀ z ∈ Ω,z ∈ b₀.e.target ∧ b₀.e.symm z ∈ v.domain) :
    RegularOn Ω (valD hE v ∘ b₀.e.symm) := by
  let d := (bundle A E).data.display b₀ hb ((bundle A E).data.localFrame v)
  have hd := regular_equation _ d (nondegenerate_section E hE)
  have hi : Ω ≤ d.domain := fun z hz =>
    ⟨(hs z hz).1,b₀.e.map_target (hs z hz).1,(hs z hz).2⟩
  have ht (z) (hz : z ∈ Ω) : (valD hE v ∘ b₀.e.symm) =ᶠ[𝓝 z] equation (sectionD E hE) d := by
    filter_upwards [Ω.isOpen.mem_nhds hz] with w hw
    exact (section_value E hE v ⟨_,(hs w hw).2⟩).trans
      (frame_value E hE v ⟨_,(hs w hw).2⟩).symm
  exact ⟨fun z hz => (hd.1 z (hi hz)).congr (ht z hz).symm,
    fun z hz => ((hd.2 z (hi hz)).and_eventually (ht z hz)).mono fun w hw =>
      hw.2.trans_ne hw.1⟩

theorem signed_ae :
    let d := inFrame eq u b₀ hb
    signedLog hE hF eq hD ∘ d.e.symm =ᵐ[volume.restrict (d.domain : Set _)]
      realLog (valD hE u.num ∘ d.e.symm) - realLog (valD hF u.den ∘ d.e.symm) -
        hD.weight d ∘ d.e.symm := by
  let d := inFrame eq u b₀ hb
  have hp := regular_val hE b₀ hb (Ω:=d.domain) u.num (fun _ hz => ⟨hz.1,hz.2.2.1⟩)
  have hn := regular_val hF b₀ hb (Ω:=d.domain) u.den (fun _ hz => ⟨hz.1,hz.2.2.2⟩)
  filter_upwards [ae_restrict_mem d.domain.isOpen.measurableSet,hp.ae_ne,hn.ae_ne] with z hz hi hj
  exact log_in_frame hE hF eq hD u b₀ hb hz.2 hi hj

theorem signed_integrable :
    let d := inFrame eq u b₀ hb
    LocallyIntegrableOn (signedLog hE hF eq hD ∘ d.e.symm) d.domain volume := by
  let d := inFrame eq u b₀ hb
  have hp := regular_val hE b₀ hb (Ω:=d.domain) u.num (fun _ hz => ⟨hz.1,hz.2.2.1⟩)
  have hn := regular_val hF b₀ hb (Ω:=d.domain) u.den (fun _ hz => ⟨hz.1,hz.2.2.2⟩)
  exact ((hp.log_L1.sub hn.log_L1).sub
    ((hD.smooth_weight d).continuousOn.locallyIntegrableOn d.domain.isOpen.measurableSet)).congr
      (signed_ae hE hF eq hD u b₀ hb).symm

theorem locally_integrable (d : (bundle A J).data.Display) :
    LocallyIntegrableOn (signedLog hE hF eq hD ∘ d.e.symm) d.domain volume := by
  intro z hz
  let v := atPoint E F (d.e.symm z)
  let e := inFrame eq v d.chart d.admitted
  have he : z ∈ e.domain := ⟨hz.1,d.source hz.2,at_mem _ _ _⟩
  have hi := signed_integrable hE hF eq hD v d.chart d.admitted z he
  rw [nhdsWithin_eq_nhds.mpr (d.domain.isOpen.mem_nhds hz)]
  exact (nhdsWithin_eq_nhds.mpr (e.domain.isOpen.mem_nhds he)) ▸ hi

def signedMetric : (bundle A J).data.SingularMetric where
  reference := hD
  correction := signedLog hE hF eq hD
  integrable := locally_integrable hE hF eq hD


end ANNS.ChapterIII.ComplexGeometry.DivisorMetric
