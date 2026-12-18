module

public import Oka.NullDivision

/-! The analytic Nullstellensatz in arbitrary finite dimension. At an arbitrary point, vanishing on the common zero set is equivalent both to radical membership and to local division of a positive power. -/

@[expose] public section
noncomputable section
namespace Oka.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open scoped Topology Classical ContDiff
open Set Filter Metric Polynomial HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {J : Type} [Fintype J] {p : V} {g : V → ℂ} (f : J → V → ℂ)
variable (hf : ∀ i, AnalyticAt ℂ (f i) p) (hg : AnalyticAt ℂ g p)

theorem vanishes (h : germAt g p hg ∈ (equations f hf).radical) :
    ∀ᶠ z in 𝓝 p, (∀ i, f i z = 0) → g z = 0 := by
  obtain ⟨n,_,c,_,e⟩ := (power_iff f hf hg).mp h
  filter_upwards [e] with z hz h
  apply eq_zero_of_pow_eq_zero (n := n)
  simpa only [h,mul_zero,Finset.sum_const_zero] using hz

variable [FiniteDimensional ℂ V]

theorem radical_iff :
    germAt g p hg ∈ (equations f hf).radical ↔
      ∀ᶠ z in 𝓝 p, (∀ i, f i z = 0) → g z = 0 :=
  ⟨vanishes f hf hg,radical f hf hg⟩

include hf hg in
theorem analytic :
    (∀ᶠ z in 𝓝 p, (∀ i, f i z = 0) → g z = 0) ↔
    ∃ (n : ℕ) (_ : 0 < n) (c : J → V → ℂ), (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ᶠ z in 𝓝 p, g z ^ n = ∑ i, c i z * f i z :=
  (radical_iff f hf hg).symm.trans (power_iff f hf hg)

theorem zero_locus {K : Type} [Fintype K] (t : K → V → ℂ)
    (ht : ∀ i, AnalyticAt ℂ (t i) p) :
    equations t ht ≤ (equations f hf).radical ↔
    ∀ᶠ z in 𝓝 p, (∀ i, f i z = 0) → ∀ j, t j z = 0 := by
  rw [equations,Ideal.span_le,Set.range_subset_iff]
  change (∀ j, germAt (t j) p (ht j) ∈ (equations f hf).radical) ↔ _
  simp only [radical_iff]
  constructor
  · intro e
    exact (Filter.eventually_all.mpr e).mono fun _ h k j => h j k
  · exact fun e j => e.mono fun _ h k => h k j
end Oka.Nullstellensatz
