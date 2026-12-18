module

public import Oka.Denominator

/-! Local comparison of closures and local closedness of analytic sets and images of embeddings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Second FiniteMap Third HolGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {a : V} {d : V → ℂ} {I : Type} [Fintype I]

theorem closure_near_mono {E F : Set X} {p : X}
    (h : ∀ᶠ x in 𝓝 p, x ∈ E → x ∈ F) :
    ∀ᶠ x in 𝓝 p, x ∈ closure E → x ∈ closure F := by
  filter_upwards [h.eventually_nhds] with x hx e
  rw [mem_closure_iff_frequently] at e ⊢
  intro t
  apply e
  filter_upwards [hx,t] with y hy ht i using ht (hy i)

theorem closure_near {E F : Set X} {p : X}
    (h : ∀ᶠ x in 𝓝 p, x ∈ E ↔ x ∈ F) :
    ∀ᶠ x in 𝓝 p, x ∈ closure E ↔ x ∈ closure F := by
  filter_upwards [closure_near_mono (h.mono fun _ e => e.mp),
    closure_near_mono (h.mono fun _ e => e.mpr)] with x e i using ⟨e,i⟩

theorem closure_embedding [LocallyCompactSpace X] [T2Space Y]
    {j : X → Y} (h : Topology.IsEmbedding j) (p : X) :
    ∀ᶠ y in 𝓝 (j p), y ∈ closure (range j) → y ∈ range j := by
  obtain ⟨K,hk,hp⟩ := exists_compact_mem_nhds p
  have e : ∀ᶠ y in 𝓝 (j p), ∀ x, j x = y → x ∈ K := by
    rw [← eventually_comap,← h.toIsInducing.nhds_eq_comap]
    exact hp
  have t : ∀ᶠ y in 𝓝 (j p), y ∈ range j → y ∈ j '' K :=
    e.mono fun _ i ⟨x,hx⟩ => ⟨x,i x hx,hx⟩
  have a := closure_near_mono t
  rw [(hk.image h.continuous).isClosed.closure_eq] at a
  exact a.mono fun _ g hx => image_subset_range _ _ (g hx)

theorem analytic_closure_near [FiniteDimensional ℂ V] (h : AnalyticSetAt Z a) :
    ∀ᶠ x in 𝓝 a, x ∈ closure Z → x ∈ Z := by
  filter_upwards [analytic_near h] with x hx t
  exact by_contra fun r => (mem_closure_iff_frequently.mp t) (analytic_away hx r)
end Oka.Grauert.Normalize
