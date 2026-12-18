module

public import Oka.NormalizeHol
public import Oka.DisjointSections

/-! Simultaneous shrinking and uniform bounds above a compact fibre. -/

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
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

theorem closed_near (c : IsClosedMap j) {P : Y → Prop}
    (t : ∀ y, j y = p → ∀ᶠ z in 𝓝 y, P z) : ∀ᶠ x in 𝓝 p, ∀ y, j y = x → P y := by
  let D := interior {y | P y}
  have e : p ∈ (j '' Dᶜ)ᶜ := by
    rintro ⟨y,hy,i⟩
    exact hy (mem_interior_iff_mem_nhds.mpr (t y i))
  filter_upwards [(c _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds e] with x hx y hy
  exact interior_subset (s := {y | P y}) (show y ∈ D from by_contra fun k => hx ⟨y,k,hy⟩)

/-- A bound for all points in all sufficiently nearby fibres. -/
theorem proper_bound (c : IsProperMap j) (t : ∀ y, j y = p → ContinuousAt r y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, ∀ y, j y = x → ‖r y‖ ≤ C := by
  have k := c.isCompact_preimage (isCompact_singleton (x := p))
  have h : ContinuousOn (fun y => ‖r y‖) (j ⁻¹' {p}) :=
    fun y hy => (t y hy).norm.continuousWithinAt
  obtain ⟨C,hC⟩ := (k.image_of_continuousOn h).bddAbove
  refine ⟨max 0 C + 1,add_nonneg (le_max_left _ _) zero_le_one,closed_near c.isClosedMap ?_⟩
  intro y e
  have i : ‖r y‖ ≤ C := hC ⟨y,e,rfl⟩
  have l := lt_of_le_of_lt (i.trans (le_max_right 0 C)) (lt_add_one _)
  exact ((t y e).norm.eventually (gt_mem_nhds l)).mono fun _ z => z.le
end Oka.Grauert.Normalize
