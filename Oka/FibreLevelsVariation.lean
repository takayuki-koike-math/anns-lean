module

public import Oka.FibreLevelsClosure

/-! The relative locus where the sequence fails to be locally constant is itself analytic, including on reducible subsets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan DimensionVector
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}
variable {E : Set Y} (j : ∀ i k : ℕ, AnalyticSubset B {y | k ≤ h y i})
variable (e : ∀ y, ∃ m, Ends (h y) m) (t : ∀ y, ∀ᶠ z in 𝓝 y, h z ≤ h y)
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] (b : Atlas B)

def varying (h : Y → ℕ → ℕ) (E : Set Y) :=
  {p | p ∈ E ∧ ¬ ∀ᶠ y in 𝓝 p, y ∈ E → h y = h p}

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem changes (hp : p ∈ E) :
    p ∈ varying h E ↔ p ∈ closure (E ∩ h ⁻¹' {h p}ᶜ) := by
  rw [mem_closure_iff_frequently]
  constructor
  · intro a w
    exact a.2 (w.mono fun y hy he => by_contra fun ne => hy ⟨he,ne⟩)
  intro a
  exact ⟨hp,fun w => a (w.mono fun y hy he => he.2 (hy he.1))⟩

include j e t
omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem varying_eq (a : AnalyticSubset B E) :
    varying h E = ⋃ v, closure (E ∩ piece h v) ∩ {y | v < h y} := by
  ext p
  rw [mem_iUnion]
  constructor
  · intro hp
    have r := (changes hp.1).mp hp
    rw [decompose e t] at r
    obtain ⟨v,w⟩ := mem_iUnion.mp r
    have l : v.val ≤ h p := closure_le j e t v.val (closure_mono inter_subset_right w)
    exact ⟨v.val,w,show v.val < h p from lt_of_le_of_ne l v.property⟩
  rintro ⟨v,w,k⟩
  apply (changes (h := h) (show p ∈ E from closure_minimal inter_subset_left a.closed w)).mpr
  rw [decompose e t]
  exact mem_iUnion.mpr ⟨⟨v,(show v < h p from k).ne⟩,w⟩

include b in
theorem analytic_varying (a : AnalyticSubset B E) : AnalyticSubset B (varying h E) := by
  rw [varying_eq j e t a]
  refine Components.analytic_union _ ?_
    (fun v => AnalyticSets.inter (closed_piece j e t b a v) (strict j e t v))
  exact (locally_finite e t).closure.subset fun _ =>
    inter_subset_left.trans (closure_mono inter_subset_right)
end Oka.Grauert.FibreLevels
