module

public import ANNS.ChapterIII.RegularWeightedEstimate

/-! # ANNS III.2.96. Passing to compact subsets of the ambient space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}

/-- Local domination is tested over subsets of the source. The set need not be compact. -/
def Dominated (e : ι → OpenPartialHomeomorph X (Model p))
    (b : ι → Model p → ℂ) (D : Set X) : Prop :=
  ∃ P, Majorant P ∧ ∀ i z, z ∈ (e i).target → (e i).symm z ∈ D → ‖b i z‖ ≤ P i z

namespace Dominated

theorem empty : Dominated e b ∅ :=
  ⟨_, Majorant.zero, fun _ _ _ h => h.elim⟩

theorem mono (hs : Dominated e b S) (h : D ⊆ S) : Dominated e b D := by
  obtain ⟨P, hp, hb⟩ := hs
  exact ⟨P, hp, fun i z hz hx => hb i z hz (h hx)⟩

theorem union (hs : Dominated e b S) (hd : Dominated e b D) :
    Dominated e b (S ∪ D) := by
  obtain ⟨P, hp, hb⟩ := hs
  obtain ⟨Q, hq, hc⟩ := hd
  refine ⟨_, hp.add hq, fun i z hz hx => ?_⟩
  rcases hx with h | h
  · exact le_add_of_le_of_nonneg (hb i z hz h) (hq.nonneg i z)
  · exact le_add_of_nonneg_of_le (hp.nonneg i z) (hc i z hz h)

theorem over_compact [TopologicalSpace Y] (hk : IsCompact T)
    (hl : ∀ y ∈ T, ∃ V ∈ 𝓝 y, Dominated e b (π ⁻¹' V)) :
    Dominated e b (π ⁻¹' T) := by
  refine hk.induction_on (p := fun V => Dominated e b (π ⁻¹' V)) empty
    (fun _ _ h ht => ht.mono (preimage_mono h))
    (fun _ _ hs ht => hs.union ht) ?_
  intro y hy
  obtain ⟨V, hv, hb⟩ := hl y hy
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hv, hb⟩

theorem summable (hd : Dominated e b D)
    (hi : ∀ i, IntegrableOn (b i) (e i).target volume)
    (h0 : ∀ i z, z ∈ (e i).target → (e i).symm z ∉ D → b i z = 0) :
    Summable (fun i => ∫ z in (e i).target, ‖b i z‖) := by
  obtain ⟨P, hp, h⟩ := hd
  refine (hp.convergence hi (fun i z hz => ?_)).1
  by_cases hx : (e i).symm z ∈ D
  · exact h i z hz hx
  rw [h0 i z hz hx, norm_zero]
  exact hp.nonneg i z

end Dominated

/-- Multiplying by the partition function in the source of a chart. -/
def weighted (e : ι → OpenPartialHomeomorph X (Model p)) (u : ι → X → ℝ)
    (b : ι → Model p → ℂ) (i : ι) (z : Model p) : ℂ :=
  u i ((e i).symm z) • b i z

namespace Weights

theorem weighted_integrable (H : Weights e u)
    (hb : ∀ i, LocallyIntegrableOn (b i) (e i).target volume) (i : ι) :
    IntegrableOn (weighted e u b i) (e i).target volume :=
  chart_weight_integrable volume (e i) (b i) (hb i) (u i) (H.continuous i)
    (H.compact i) (H.inside i)

theorem convergence [TopologicalSpace Y] (H : Weights e u)
    (hb : ∀ i, LocallyIntegrableOn (b i) (e i).target volume)
    (hk : IsCompact T)
    (hl : ∀ y ∈ T, ∃ V ∈ 𝓝 y, Dominated e (weighted e u b) (π ⁻¹' V))
    (h0 : ∀ i z, z ∈ (e i).target → π ((e i).symm z) ∉ T → b i z = 0) :
    Summable (fun i => ∫ z in (e i).target, ‖weighted e u b i z‖) :=
  (Dominated.over_compact hk hl).summable (H.weighted_integrable hb) fun i z hz hx => by
    rw [weighted, h0 i z hz hx, smul_zero]

end Weights

end ANNS.ChapterIII.RegularIntegration
