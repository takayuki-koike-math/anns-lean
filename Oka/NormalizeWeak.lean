module

public import Oka.NormalizeRegular

/-! Weakly holomorphic functions on abstract reduced spaces. -/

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

/-- Weak holomorphicity is tested on the regular locus. At a singular point only
local boundedness and nearby regular values matter. -/
def Weak (A : Functions X) (p : X) (f : X → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, x ∈ reg A → Hol A x f ∧ ‖f x‖ ≤ C

theorem weak_iff :
    Weak A p f ↔ ∃ C : ℝ, ∀ᶠ x in 𝓝[reg A] p, Hol A x f ∧ ‖f x‖ ≤ C := by
  constructor
  · rintro ⟨C,_,t⟩
    exact ⟨C,eventually_nhdsWithin_iff.mpr t⟩
  rintro ⟨C,h⟩
  exact ⟨max 0 C,le_max_left _ _,eventually_nhdsWithin_iff.mp
    (h.mono fun _ e => ⟨e.1,e.2.trans (le_max_right _ _)⟩)⟩

theorem Weak.near (h : Weak A p f) : ∀ᶠ x in 𝓝 p, Weak A x f := by
  obtain ⟨C,hC,t⟩ := h
  exact t.eventually_nhds.mono fun _ hy => ⟨C,hC,hy⟩

theorem Weak.hol (h : Weak A p f) (e : p ∈ reg A) : Hol A p f := by
  obtain ⟨_,_,t⟩ := h
  exact (t.self_of_nhds e).1

theorem Weak.congr (h : Weak A p f) (e : f =ᶠ[𝓝[reg A] p] g) : Weak A p g := by
  obtain ⟨C,hC,t⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [t,(eventually_nhdsWithin_iff.mp e).eventually_nhds] with y hy he hreg
  have j : f =ᶠ[𝓝 y] g := by
    filter_upwards [he,(open_reg A).mem_nhds hreg] with z hz h using hz h
  exact ⟨(hy hreg).1.congr j, j.self_of_nhds ▸ (hy hreg).2⟩

theorem Hol.weak (h : Hol A p f) : Weak A p f := by
  have e := h.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖f p‖ < ‖f p‖ + 1 by exact lt_add_one _))
  refine ⟨‖f p‖ + 1,add_nonneg (norm_nonneg _) zero_le_one,?_⟩
  filter_upwards [h.near,e] with y hy he _
  exact ⟨hy,le_of_lt he⟩
end Oka.Grauert.Normalize
