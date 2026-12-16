module

public import Oka.ChartRelations
public import Oka.SecondInduction

/-! The common local generators supplied by Oka II are invariant under chart changes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]


/-- Uniform generators of all functions vanishing on Z, in a single manifold chart. -/
structure VanishingFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (Z : Set X) (p : X) where
  domain : Set X
  isOpen : IsOpen domain
  mem : p ∈ domain
  count : ℕ
  g : Fin count → X → ℂ
  hol : ∀ i q, q ∈ domain → HolNear E (g i) q
  vanishes : ∀ i q, q ∈ domain → q ∈ Z → g i q = 0
  generate : ∀ q ∈ domain, ∀ f : X → ℂ, HolNear E f q →
    (∀ᶠ z in 𝓝 q, z ∈ Z → f z = 0) →
    ∃ c : Fin count → X → ℂ, (∀ i, HolNear E (c i) q) ∧
      ∀ᶠ z in 𝓝 q, f z = ∑ i, c i z * g i z

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X]

theorem vanishing_in_chart (Z : Set X) (p : X) {n : ℕ} (f : Fin n → X → ℂ)
    (hf : ∀ i, HolNear E (f i) p) (he : ∀ᶠ z in 𝓝 p, z ∈ Z ↔ ∀ i, f i z = 0) :
    Nonempty (VanishingFamily E Z p) := by
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hZ : Second.AnalyticSetAt (e.symm ⁻¹' Z) (e p) :=
    ⟨n, fun i y => f i (e.symm y), fun i => in_coordinates hp (hf i),
      (chart_inverse_tendsto hp).eventually he⟩
  obtain ⟨m, g, ha, hv, hg⟩ := Second.okaII E _ _ hZ
  have ht := (e.continuousAt hp).tendsto
  have hag := Filter.eventually_all.mpr (fun i => (ha i).eventually_analyticAt)
  obtain ⟨U, hsub, hU, hpU⟩ := mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 p, x ∈ e.source from e.open_source.mem_nhds hp).and
      (ht.eventually (hag.and (hv.and hg))))
  refine ⟨{ domain := U, isOpen := hU, mem := hpU, count := m,
            g := fun i z => g i (e z), hol := ?_, vanishes := ?_, generate := ?_ }⟩
  · intro i q hq
    exact from_coordinates (p := p) (hsub hq).1 ((hsub hq).2.1 i)
  · intro i q hq hqZ
    exact (hsub hq).2.2.1 (by simpa only [mem_preimage, e.left_inv (hsub hq).1] using hqZ) i
  · intro q hq b hb hz
    have hqs : q ∈ e.source := (hsub hq).1
    obtain ⟨c, hc, hec⟩ := (hsub hq).2.2.2 (fun y => b (e.symm y))
      (in_coordinates hqs hb) ((chart_inverse_tendsto hqs).eventually hz)
    refine ⟨fun j z => c j (e z), fun j => from_coordinates (p := p) hqs (hc j), ?_⟩
    filter_upwards [e.open_source.mem_nhds hqs, (e.continuousAt hqs).tendsto.eventually hec]
      with z hzs hze
    simpa only [e.left_inv hzs] using hze

end Oka.AnalyticSheaf
