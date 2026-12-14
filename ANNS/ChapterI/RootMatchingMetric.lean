module

public import ANNS.ChapterI.MatchingCost

/-! # Exercise I.1(ii). The matching metric induces exactly the quotient topology. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.RootContinuity.Rouche

open Filter Topology Complex Metric Polynomial
open scoped BigOperators
variable {n : ℕ}

def matchingDist (x y : SymmetricRootSpace n) : ℝ :=
  Quotient.lift₂ cost (fun _ _ _ _ h₁ h₂ ↦ cost_congr h₁ h₂) x y

abbrev pack (z : Fin n → ℂ) : SymmetricRootSpace n := Quotient.mk _ z

theorem pack_perm (w : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) : pack (w ∘ σ)=pack w :=
  Quotient.sound (perm_coefficients w σ)

theorem quotient_topology (s : Set (SymmetricRootSpace n)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0,∀ y,matchingDist x y < ε → y ∈ s := by
  change IsOpen (pack ⁻¹' s) ↔ _
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨z,rfl⟩ := Quotient.exists_rep x
    obtain ⟨ε,hε,hs⟩ := h z hx
    refine ⟨ε,hε,?_⟩
    intro y hy
    obtain ⟨w,rfl⟩ := Quotient.exists_rep y
    change pack w ∈ s
    rw [← pack_perm w (optimal z w)]
    exact hs (show w ∘ optimal z w ∈ ball z ε from hy)
  · intro h z hz
    obtain ⟨ε,hε,hs⟩ := h (pack z) hz
    exact ⟨ε,hε,fun w hw ↦ hs (pack w) ((cost_le_dist z w).trans_lt hw)⟩

@[instance_reducible] def matchingMetric (n : ℕ) : MetricSpace (SymmetricRootSpace n) :=
  MetricSpace.ofDistTopology matchingDist
    (fun x ↦ Quotient.inductionOn x (fun z ↦ (cost_zero_iff z z).mpr rfl))
    (fun x y ↦ Quotient.inductionOn₂ x y cost_comm)
    (fun x y z ↦ Quotient.inductionOn₃ x y z cost_triangle)
    quotient_topology
    (fun x y ↦ Quotient.inductionOn₂ x y (fun z w hz ↦ Quotient.sound ((cost_zero_iff z w).mp hz)))

/-- Defined by a choice of ordered roots using only the algebraic splitting theorem. -/
def viaDisks (a : Fin n → ℂ) : SymmetricRootSpace n := pack (coefficients_surjective a).choose

theorem viaDisks_continuous : Continuous (viaDisks (n:=n)) := by
  let : MetricSpace (SymmetricRootSpace n) := matchingMetric n
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff']
  intro ε hε
  have h := eventually_match (coefficients_surjective a).choose hε
  rw [(coefficients_surjective a).choose_spec] at h
  filter_upwards [h] with b hb
  obtain ⟨σ,hσ⟩ := hb _ (coefficients_surjective b).choose_spec
  rw [dist_comm]
  exact (cost_le _ _ σ).trans_lt hσ

theorem viaDisks_eq (a : Fin n → ℂ) : viaDisks a=unorderedRoots a := by
  exact (unorderedRoots_coefficients (coefficients_surjective a).choose).symm.trans
    (congrArg unorderedRoots (coefficients_surjective a).choose_spec)

theorem lemma_1_3_rouche {T : Type*} [TopologicalSpace T] (a : T → Fin n → ℂ)
    (ha : ∀ i,Continuous (fun t ↦ a t i)) : Continuous (fun t ↦ unorderedRoots (a t)) :=
  (viaDisks_continuous.comp (continuous_pi ha)).congr (fun t ↦ viaDisks_eq (a t))

end ANNS.RootContinuity.Rouche
