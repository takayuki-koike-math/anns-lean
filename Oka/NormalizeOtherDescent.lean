module

public import Oka.NormalizeInverseGerms

/-! Every holomorphic germ along the full fibre of any normalization gives a weak base germ. -/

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
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)

include h in
theorem IsNormalization.near {P : Y → Prop}
    (t : ∀ y, j y = p → ∀ᶠ z in 𝓝 y, P z) : ∀ᶠ x in 𝓝 p, ∀ y, j y = x → P y := by
  let D : Opens Y := ⟨interior {y | P y},isOpen_interior⟩
  obtain ⟨U,hp,i⟩ := h.finite.closed p D fun y =>
    mem_interior_iff_mem_nhds.mpr (t _ y.property)
  filter_upwards [U.isOpen.eventually_mem hp] with x hx y hy
  exact interior_subset (s := {y | P y}) (i (show j y ∈ U by rwa [hy]))

/-- A holomorphic function on a neighbourhood of a full fibre descends
to a weak germ. No identification with the constructed space is used. -/
theorem IsNormalization.weak (t : ∀ y, j y = p → Hol B y r) :
    Weak A p (r ∘ h.choose) := by
  obtain ⟨C,hC⟩ := ((h.finite.finite p).image (fun y => ‖r y‖)).bddAbove
  have bound (y : Y) (e : j y = p) : ∀ᶠ z in 𝓝 y, ‖r z‖ ≤ max 0 C + 1 := by
    have i : ‖r y‖ ≤ C := hC ⟨y,e,rfl⟩
    have l := lt_of_le_of_lt (i.trans (le_max_right 0 C)) (lt_add_one _)
    exact ((t y e).continuousAt.norm.eventually (gt_mem_nhds l)).mono fun _ k => k.le
  refine ⟨max 0 C + 1,add_nonneg (le_max_left _ _) zero_le_one,?_⟩
  filter_upwards [h.near bound,h.near (fun y hy => (t y hy).near)] with x hx i hr
  exact ⟨h.choose_hol hr (i _ (h.choose_proj x)),hx _ (h.choose_proj x)⟩
end Oka.Grauert.Normalize
