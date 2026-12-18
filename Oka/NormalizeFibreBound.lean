module

public import Oka.NormalizeExistence

/-! Local fibrewise bounds for the descent of regular-locus functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- Arbitrary neighbourhood conditions on all points over p hold simultaneously
on all fibres sufficiently near p. -/
theorem fibre_near {r : Branch A → Prop} (h : ∀ w : Branch A, w.base = p →
    ∀ᶠ z in 𝓝 w, r z) : ∀ᶠ x in 𝓝 p, ∀ z : Branch A, z.base = x → r z := by
  filter_upwards [shrink (s := interior {z | r z}) isOpen_interior
    (fun w hw => mem_interior_iff_mem_nhds.mpr (h w hw))] with x hx z hz
  exact interior_subset (hx z hz)

/-- One bound suffices on the inverse image of a base neighbourhood. -/
theorem fibre_bound (a : Atlas A) (h : ∀ w : Branch A, w.base = p → ContinuousAt b w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, ∀ z : Branch A, z.base = x → ‖b z‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((finite a p).image (fun z => ‖b z‖)).bddAbove
  refine ⟨max 0 C + 1, add_nonneg (le_max_left _ _) zero_le_one, fibre_near ?_⟩
  intro w hw
  have e : ‖b w‖ ≤ C := hC ⟨w,hw,rfl⟩
  have j := lt_of_le_of_lt (e.trans (le_max_right 0 C)) (lt_add_one _)
  exact ((h w hw).norm.eventually (gt_mem_nhds j)).mono fun _ t => le_of_lt t
end Oka.Grauert.Normalize
