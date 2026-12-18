module

public import Oka.FibreLevelsPieces

/-! Even an arbitrary union of dimension loci has analytic closure. The assertion also holds within an analytic subset. -/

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

include e t
omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem decompose (E : Set Y) (F : Set (ℕ → ℕ)) :
    closure (E ∩ h ⁻¹' F) = ⋃ v : F, closure (E ∩ piece h v.val) := by
  let G : F → Set Y := fun v => E ∩ piece h v.val
  have l : LocallyFinite G :=
    ((locally_finite e t).comp_injective (Subtype.val_injective (p := fun x => x ∈ F))).subset
      (fun _ => inter_subset_right)
  have i : E ∩ h ⁻¹' F = ⋃ v, G v := by
    ext y
    rw [mem_iUnion]
    constructor
    · exact fun w => ⟨⟨h y,w.2⟩,w.1,rfl⟩
    · rintro ⟨v,x,w⟩
      exact ⟨x,show h y ∈ F from (show h y = v.val from w).symm ▸ v.property⟩
  rw [i,l.closure_iUnion]

include j e t b
theorem closed_piece (a : AnalyticSubset B E) (v : ℕ → ℕ) :
    AnalyticSubset B (closure (E ∩ piece h v)) := by
  rw [diff,show E ∩ ({y | v ≤ h y} \ {y | v < h y}) =
    (E ∩ {y | v ≤ h y}) \ {y | v < h y} from by ext; exact and_assoc.symm]
  exact AnalyticSets.difference b (AnalyticSets.inter a (lower j e t v)) (strict j e t v)

theorem closed_union (a : AnalyticSubset B E) (F : Set (ℕ → ℕ)) :
    AnalyticSubset B (closure (E ∩ h ⁻¹' F)) := by
  let G : F → Set Y := fun v => E ∩ piece h v.val
  have l : LocallyFinite G :=
    ((locally_finite e t).comp_injective (Subtype.val_injective (p := fun x => x ∈ F))).subset
      (fun _ => inter_subset_right)
  rw [decompose e t E F]
  exact Components.analytic_union _ l.closure (fun v => closed_piece j e t b a v.val)

theorem boundary (a : AnalyticSubset B E) (F : Set (ℕ → ℕ)) :
    AnalyticSubset B (closure (E ∩ h ⁻¹' F) ∩ closure (E ∩ h ⁻¹' Fᶜ)) :=
  AnalyticSets.inter (closed_union j e t b a F) (closed_union j e t b a Fᶜ)
end Oka.Grauert.FibreLevels
