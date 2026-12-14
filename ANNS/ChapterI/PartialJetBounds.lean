module

public import ANNS.ChapterI.MultiIndexSeminorms
public import ANNS.ChapterI.CompactJetBounds

/-! # Higher transition estimates in the exact multiindex notation of ANNS -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.PartialJetBounds
open SmoothPartials SmoothFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (b : Module.Basis (Fin d) ℝ E)

theorem norm_jet_le_of_partials (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ {U : Set E},IsOpen U → ∀ f : E → ℂ,ContDiffOn ℝ ∞ f U →
      ∀ x ∈ U,∀ B : ℝ,0 ≤ B →
        (∀ α : MultiIndex d n,‖coordinatePartial b α f x‖ ≤ B) →
        ‖iteratedFDeriv ℝ n f x‖ ≤ c * B := by
  obtain ⟨c,_,hc⟩ := norm_le_coefficients b n
  refine ⟨c,c.coe_nonneg,?_⟩
  intro U hU f hf x hx B hB hb
  apply (hc _).trans
  apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro v
  change ‖iteratedFDeriv ℝ n f x (b ∘ v)‖ ≤ B
  rw [iteratedFDeriv_eq_partial b hU hf v hx]
  exact hb _

theorem jets_up_to_le_of_partials (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ {U : Set E},IsOpen U → ∀ f : E → ℂ,ContDiffOn ℝ ∞ f U →
      ∀ x ∈ U,∀ B : ℝ,0 ≤ B →
        (∀ q ≤ n,∀ α : MultiIndex d q,‖coordinatePartial b α f x‖ ≤ B) →
        ∀ q ≤ n,‖iteratedFDeriv ℝ q f x‖ ≤ c * B := by
  choose c hc hb using norm_jet_le_of_partials b
  refine ⟨∑ q ∈ Finset.range (n+1),c q,Finset.sum_nonneg (fun q _ ↦ hc q),?_⟩
  intro U hU f hf x hx B hB hpartial q hq
  exact (hb q hU f hf x hx B hB (hpartial q hq)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ hc q)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))) hB)

theorem partial_le_norm_jet {U : Set E} (hU : IsOpen U) {f : E → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) {x : E} (hx : x ∈ U) {n : ℕ} (α : MultiIndex d n) :
    ‖coordinatePartial b α f x‖ ≤ ‖coefficientsCLM b n‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  rw [partial_eq_iteratedFDeriv b hU hf α hx]
  exact (norm_le_pi_norm (coefficients b n (iteratedFDeriv ℝ n f x)) (canonicalDirections α)).trans
    ((coefficientsCLM b n).le_opNorm _)

variable {U V S : Set E} (hU : IsOpen U) (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    (φ : E → E) (hφ : ContDiffOn ℝ ∞ φ V) (hφU : MapsTo φ V U)

include hU hV hS hSV hφ hφU in
/-- Actual coordinate partials of a smooth matrix pullback are bounded by source partials through n. -/
theorem matrix_partial_bound {ι : Type*} [Fintype ι] (A : ι → E → ℂ)
    (hA : ∀ i,ContDiffOn ℝ ∞ (A i) V) (n : ℕ) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : ι → E → ℂ),(∀ i,ContDiffOn ℝ ∞ (f i) U) →
      ∀ x ∈ S,∀ B : ℝ,0 ≤ B →
        (∀ i,∀ q ≤ n,∀ α : MultiIndex d q,‖coordinatePartial b α (f i) (φ x)‖ ≤ B) →
        ∀ α : MultiIndex d n,
          ‖coordinatePartial b α (fun y ↦ ∑ i,A i y * f i (φ y)) x‖ ≤ c * B := by
  obtain ⟨J,hJ,hjet⟩ := jets_up_to_le_of_partials b n
  obtain ⟨c,hc,hcjet⟩ := CompactJetBounds.sum_mul_comp_bound hU hV hS hSV φ hφ hφU A hA n
  refine ⟨‖coefficientsCLM b n‖ * c * J,by positivity,?_⟩
  intro f hf x hx B hB hp α
  have hsmooth : ContDiffOn ℝ ∞ (fun y ↦ ∑ i,A i y * f i (φ y)) V :=
    ContDiffOn.sum (fun i _ ↦ (hA i).mul ((hf i).comp hφ hφU))
  apply (partial_le_norm_jet b hV hsmooth (hSV hx) α).trans
  have hbound := hcjet f hf x hx (J*B) (mul_nonneg hJ hB)
    (fun i ↦ hjet hU (f i) (hf i) (φ x) (hφU (hSV hx)) B hB (hp i))
  calc
    _ ≤ ‖coefficientsCLM b n‖ * (c * (J*B)) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg (coefficientsCLM b n))
    _ = _ := by ring

end ANNS.PartialJetBounds
