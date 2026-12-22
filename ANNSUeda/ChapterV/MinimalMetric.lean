module

public import ANNSUeda.ChapterV.LogExcess
public import ANNSUeda.ChapterV.LogScale

/-! # ANNS V.4.4–5. Minimal singularity type for effective divisors on complex manifolds. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}


namespace DiscWeights
open ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic Real Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X]
  {U V : Set X} {f g : X → WithBot ℝ} {x : X}
local notation "Iₑ" => 𝓘(ℂ,E)

variable {J : Type} {D : Divisor E Z J}
  {φ : J → X → WithBot ℝ}

/-- Boundedness hypothesis in V.4.4–5. Nonnegativity is required on the given
punctured neighborhood only. -/
def BoundedTests (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    (Z : Set X) (ψ : X → ℝ) : Prop :=
  ∀ (U : Set X) (u : X → ℝ),IsOpen U → Z ⊆ U →
    On E (U \ Z) (Plane.ofReal u) → (∀ x ∈ U \ Z,0 ≤ u x) →
      Slower Z u ψ → BoundedAbove Z u

/-- Minimality in metric weights, including comparison at singular centers.
There is a single additive constant and a single neighborhood of the support. -/
def Minimal (D : Divisor E Z J) : Prop :=
  PshMetric D D.canonical ∧
  ∀ φ, PshMetric D φ → ∃ (V : Set X) (c : ℝ),IsOpen V ∧ Z ⊆ V ∧
      ∀ i x,x ∈ D.patch i ∩ V → φ i x ≤ D.canonical i x + ↑c

/-- Already finite psh weights are excluded. No differentiability of a
hypothetical semipositive metric is needed for the contradiction. -/
def NoFinite (D : Divisor E Z J) : Prop :=
  ¬ ∃ φ : J → X → ℝ,PshMetric D (fun i => Plane.ofReal (φ i))

theorem Minimal.noFinite (h : Minimal D) (hn : Z.Nonempty) : NoFinite D := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover hx)
  rintro ⟨v,hv⟩
  obtain ⟨V,_,_,hs,he⟩ := h.2 _ hv
  have hl := he i x ⟨hi,hs hx⟩
  rw [D.pole i x hi hx,WithBot.bot_add] at hl
  exact (WithBot.bot_lt_coe _).not_ge hl

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem minimal_of_log_bound (hc : IsCompact Z) (hr : Adapted D r)
    (hl : Slower Z (logHeight r) ψ) (h : BoundedTests E Z ψ) : Minimal D := by
  refine ⟨D.canonical_psh,?_⟩
  intro φ hw
  obtain ⟨C,he⟩ := hw.log_bound hc hr
  have hh := hl.of_log_bound hr.scale (Eventually.of_forall (D.excess_nonneg φ)) he
  exact hw.domination (h _ _ (isOpen_iUnion D.op) D.cover hw.psh_excess
    (fun x _ => D.excess_nonneg φ x) hh)

/-- ANNS V.4.4, assuming only an upper comparison for the reference norm. -/
theorem lemma_4_4 (hc : IsCompact Z) (hn : Z.Nonempty) (hr : Adapted D r)
    (ha : 0 < a) (h : BoundedTests E Z (power r a)) : Minimal D ∧ NoFinite D := by
  have hm := minimal_of_log_bound hc hr (hr.scale.log_power ha) h
  exact ⟨hm,hm.noFinite hn⟩

/-- ANNS V.4.5 with the logarithmic test at any single exponent above 1. -/
theorem remark_4_5 (hc : IsCompact Z) (hn : Z.Nonempty) (hr : Adapted D r)
    (ha : 1 < a) (h : BoundedTests E Z (logPower r a)) : Minimal D ∧ NoFinite D := by
  have hm := minimal_of_log_bound hc hr (hr.scale.log_logPower ha) h
  exact ⟨hm,hm.noFinite hn⟩

end DiscWeights

end
end ANNS.ChapterV
