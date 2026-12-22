module

public import ANNS.ChapterIII.CompactDivisorCut

/-! # ANNS III.2.146. Smooth adapted metrics for signed compactly supported divisors -/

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

structure Adapted (D : Weil.Divisor A.object) (g : (divisorBundle D).data.Metric) : Prop where
  unit : ∃ K : Set X, IsCompact K ∧ Weil.support D ⊆ K ∧ ∀ x ∉ K,size D g x = 1

theorem adapted_adjust {χ : X → ℝ} (hf : A.RealCOn ∞ χ univ) (hk : HasCompactSupport χ)
    (hc : ∀ y ∈ Weil.support D,χ =ᶠ[𝓝 y] 1) :
    Adapted D (adjust g (smooth_correction D g hf hc)) := by
  refine ⟨tsupport χ,hk,fun y hy => subset_closure ?_,fun _ hx => unit_outside D g hf hc hx⟩
  change χ y ≠ 0
  rw [(hc _ hy).eq_of_nhds,Pi.one_apply]
  exact one_ne_zero

include A in
theorem adapted_exists (b : A.Pure n) (hd : IsCompact (Weil.support D)) :
    ∃ h : (divisorBundle D).data.Metric, Adapted D h := by
  obtain ⟨χ,hχ,hk,hc⟩ := cutoff b hd
  obtain ⟨h⟩ := (divisorBundle D).data.metric_exists_countable
  exact ⟨_,adapted_adjust D h hχ hk hc⟩

variable {D g g'}
theorem Adapted.log_compact (ha : Adapted D g) : HasCompactSupport (logD D g) := by
  obtain ⟨K,hk,_,hu⟩ := ha.unit
  refine HasCompactSupport.intro hk fun y hy => ?_
  change Real.log (size D g y) = 0
  rw [hu y hy,Real.log_one]

theorem size_change (x : X) :
    size D g' x = Real.exp (-g.ψ g' x) * size D g x := by
  unfold size
  rw [g.rescale g',Complex.re_ofReal_mul]

theorem Adapted.ratio_compact (ha : Adapted D g) (hb : Adapted D g') :
    HasCompactSupport (g.ψ g') := by
  obtain ⟨K,hk,_,hu⟩ := ha.unit
  obtain ⟨J,hj,_,hv⟩ := hb.unit
  refine HasCompactSupport.intro (hk.union hj) fun y hy => ?_
  have he := size_change (D:=D) (g:=g) (g':=g') y
  rw [hu _ (fun h => hy (Or.inl h)),hv _ (fun h => hy (Or.inr h)),mul_one] at he
  exact neg_eq_zero.mp (Real.exp_injective (he.symm.trans Real.exp_zero.symm))

end ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport