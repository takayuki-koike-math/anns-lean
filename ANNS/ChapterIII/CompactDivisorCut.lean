module

public import ANNS.ChapterIII.CompactDivisorLog
public import ANNS.ChapterIII.NadelPlateau

/-! # ANNS III.2.146. Cutting off the logarithm and normalizing the metric at infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport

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


open Atlas Cartier Cartier.Twist PairFrame
variable [T2Space X] [SecondCountableTopology X] (D : Weil.Divisor A.object)
    (g g' : (divisorBundle D).data.Metric)

include A in
theorem cutoff (b : A.Pure n) {S : Set X} (hc : IsCompact S) :
    ∃ χ : X → ℝ, A.RealCOn ∞ χ univ ∧ HasCompactSupport χ ∧ ∀ x ∈ S, χ =ᶠ[𝓝 x] 1 := by
  let := b.charted
  let := b.real ∞
  let := A.locallyCompact
  obtain ⟨K,hK,hc',_⟩ := exists_compact_between hc isOpen_univ (subset_univ S)
  obtain ⟨f,hf,hs',_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,H n) (n := ⊤) hc.isClosed hc'
  exact ⟨f,b.realCOn_iff.mpr f.contMDiff,HasCompactSupport.intro hK hs',
    fun _ hx => hf.filter_mono (nhds_le_nhdsSet hx)⟩

def correction (χ : X → ℝ) (x : X) := (1-χ x)*logD D g x

theorem smooth_correction {χ : X → ℝ} (hf : A.RealCOn ∞ χ univ)
    (hc : ∀ y ∈ Weil.support D,χ =ᶠ[𝓝 y] 1) :
    A.RealCOn ∞ (correction D g χ) univ := by
  intro y _
  by_cases hy : y ∈ Weil.support D
  · unfold RealCAt RealCIn
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [((A.chart y).e.tendsto_symm (A.mem y)).eventually (hc y hy)] with z hz
    change (1 - χ _) * _ = 0
    rw [hz,Pi.one_apply,sub_self,zero_mul]
  have h₁ := hf y trivial
  have h₂ := logD_smooth D g hy
  unfold RealCAt RealCIn at h₁ h₂ ⊢
  exact ((contDiffAt_const (c := (1:ℝ))).sub h₁).mul h₂

def size (x : X) := (g.form x (representative D x) (representative D x)).re

theorem size_coe (x : X) :
    (size D g x : ℂ) = g.form x (representative D x) (representative D x) :=
  Complex.conj_eq_iff_re.mp (g.symm _ _ _).symm

theorem size_pos (hx : x ∉ Weil.support D) : 0 < size D g x := by
  rw [← Complex.zero_lt_real,size_coe]
  exact g.pos x _ (off_support D hx)

theorem unit_outside {χ : X → ℝ} (hf : A.RealCOn ∞ χ univ)
    (hc : ∀ y ∈ Weil.support D,χ =ᶠ[𝓝 y] 1) (hx : x ∉ tsupport χ) :
    size D (adjust g (smooth_correction D g hf hc)) x = 1 := by
  have hz : χ x = 0 := not_not.mp (fun h => hx (subset_closure h))
  have hd : x ∉ Weil.support D := fun h => (show (0:ℝ) ≠ 1 from zero_ne_one)
    (hz.symm.trans (hc _ h).eq_of_nhds)
  unfold size
  rw [adjust_form,Complex.re_ofReal_mul,correction,hz,sub_zero,one_mul,Real.exp_neg]
  change (Real.exp (Real.log (size D g x)))⁻¹ * size D g x = 1
  rw [Real.exp_log (size_pos D g hd)]
  exact inv_mul_cancel₀ (size_pos D g hd).ne'

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport