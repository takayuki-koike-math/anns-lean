module

public import ANNS.ChapterI.TubularShrinking
public import Mathlib.Topology.Metrizable.Urysohn

/-! # I.8.4. Shrinking by distance to the zero section in the total space -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology

namespace ANNS.NormalTube

open Metric TubularRadius

variable {B V C : Type*} [MetricSpace B] [MetricSpace V] [MetricSpace C]
    {π : V → B} {σ : B → V} {F : V → C} {i : B → C}

omit [MetricSpace C] in
theorem small_tube (π : V → B) (hσ : Continuous σ) {b : B} {W : Set V} (hW : W ∈ 𝓝 (σ b)) :
    ∃ s>0,tube π (fun z ↦ dist z (σ (π z))) b s ⊆ W := by
  obtain ⟨ε,he,hh⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp (hσ.continuousAt (x:=b)) (ε/2) (by positivity)
  refine ⟨min δ (ε/2),by positivity,fun z hz ↦ hh ?_⟩
  have ht := h ((lt_min_iff.mp hz.1).1)
  exact (dist_triangle _ _ _).trans_lt (by
    have hl : dist z (σ (π z))<ε/2 := (lt_min_iff.mp hz.2).2
    linarith)

theorem shrink (hπ : Continuous π) (hσ : Continuous σ) (hπσ : ∀ b,π (σ b)=b)
    (hi : Isometry i) (he : ∀ b,F (σ b)=i b) {U : Set V} (hu : IsOpen U)
    (hc : ContinuousOn F U)
    (hl : ∀ b,∃ W ∈ 𝓝 (σ b),W ⊆ U ∧ InjOn F W) :
    ∃ N : Set V, IsOpen N ∧ N ⊆ U ∧ (∀ b, σ b ∈ N) ∧ InjOn F N := by
  let ν (z : V) := dist z (σ (π z))
  have ht : ∀ b, ∃ r>0, tube π ν b r ⊆ U ∧ InjOn F (tube π ν b r) := by
    intro b
    obtain ⟨W,hw,hU,hin⟩ := hl b
    obtain ⟨δ,hδ,h⟩ := small_tube π hσ hw
    exact ⟨δ,hδ,h.trans hU,hin.mono h⟩
  have hν : Continuous ν := continuous_id.dist (hσ.comp hπ)
  have hr : Continuous (fun v ↦ radius π ν F U (π v)/8) :=
    ((radius_lipschitz π ν F U ht).continuous.comp hπ).div_const 8
  have hs : IsOpen (shrunk π ν F U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have h₀ := hu.mem_nhds hv.1
    have h₁ := (isOpen_lt hν hr).mem_nhds hv.2.1
    have h₂ := (hc.continuousAt h₀).dist (hi.continuous.comp hπ).continuousAt
    exact inter_mem h₀ (inter_mem h₁ (h₂.eventually_lt hr.continuousAt hv.2.2))
  refine ⟨_,hs,fun _ h ↦ h.1,?_,injOn_shrunk π ν F U i hi ht⟩
  apply zero_mem_shrunk π ν F U i σ hπσ (fun b ↦ by simp [ν,hπσ]) he _ ht
  intro b
  obtain ⟨W,hw,hU,_⟩ := hl b
  exact hU (mem_of_mem_nhds hw)

theorem shrink_embedded {B V C : Type*} [TopologicalSpace B] [TopologicalSpace V]
    [TopologicalSpace C] [MetrizableSpace V] [MetrizableSpace C]
    {π : V → B} {σ : B → V} {F : V → C} {i : B → C}
    (hπ : Continuous π) (hσ : Continuous σ) (hπσ : ∀ b,π (σ b)=b)
    (hi : IsEmbedding i) (he : ∀ b,F (σ b)=i b) {U : Set V} (hu : IsOpen U)
    (hc : ContinuousOn F U)
    (hl : ∀ b,∃ W ∈ 𝓝 (σ b),W ⊆ U ∧ InjOn F W) :
    ∃ N : Set V, IsOpen N ∧ N ⊆ U ∧ (∀ b, σ b ∈ N) ∧ InjOn F N := by
  let := metrizableSpaceMetric V
  let := metrizableSpaceMetric C
  let := hi.comapMetricSpace i
  exact shrink hπ hσ hπσ (show Isometry i from fun _ _ ↦ rfl) he hu hc hl

end ANNS.NormalTube
