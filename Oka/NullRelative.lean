module

public import Oka.Nullstellensatz
public import Oka.SecondInduction

/-! The relative form on an analytic subset, obtained by adjoining its equations and then restricting the resulting identity. -/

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

include hf hg
theorem relative [FiniteDimensional ℂ V] {Z : Set V} (hZ : Second.AnalyticSetAt Z p)
    (h : ∀ᶠ z in 𝓝 p, z ∈ Z → (∀ i, f i z = 0) → g z = 0) :
    ∃ (n : ℕ) (_ : 0 < n) (c : J → V → ℂ), (∀ i, AnalyticAt ℂ (c i) p) ∧
      ∀ᶠ z in 𝓝 p, z ∈ Z → g z ^ n = ∑ i, c i z * f i z := by
  obtain ⟨m,t,ht,e⟩ := hZ
  let b : J ⊕ Fin m → V → ℂ := Sum.elim f t
  have hb (j) : AnalyticAt ℂ (b j) p := by cases j with
    | inl i => exact hf i
    | inr i => exact ht i
  have d : ∀ᶠ z in 𝓝 p, (∀ j, b j z = 0) → g z = 0 := by
    filter_upwards [e,h] with z hz he k
    exact he (hz.mpr (fun j => k (.inr j))) (fun j => k (.inl j))
  obtain ⟨n,hn,c,hc,k⟩ := (analytic b hb hg).mp d
  refine ⟨n,hn,fun j => c (.inl j),fun j => hc _,?_⟩
  filter_upwards [k,e] with z hz he h
  rw [hz,Fintype.sum_sum_type]
  simp only [b,Sum.elim_inl,Sum.elim_inr,he.mp h,mul_zero,Finset.sum_const_zero,add_zero]
end Oka.Nullstellensatz
