module

public import Oka.NormalizeRiemannSections

/-! Actual sheaf sections extend exactly when locally bounded along the original open set. -/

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
variable {E : Set X} {C : ℝ}

def BoundedAlong (A : Functions X) (U D : Opens X) (s : Coeff A.R D) : Prop :=
  ∀ p ∈ U, ∃ C : ℝ, ∀ᶠ y in 𝓝 p, ∀ hy : y ∈ D, ‖A.ev ⟨y,hy⟩ s‖ ≤ C

theorem bounded_restriction (i : D ≤ U) (s : Coeff A.R U) :
    BoundedAlong A U D (ρ A.R i s) := by
  intro p hp
  have c := (sectionFn_hol (A := A) s hp).continuousAt
  refine ⟨‖sectionFn A U s p‖ + 1,?_⟩
  filter_upwards [c.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy h
  rw [A.res,← sectionFn_apply s (i h)]
  exact hy.le

/-- A section off an analytic exceptional set admits a unique extension
if and only if it is locally bounded near the omitted points. -/
theorem riemann_iff (a : Atlas A) (hE : AnalyticSubset A E) (d : Dense Eᶜ)
    (n : ∀ x ∈ U, NormalAt A x) (i : D ≤ U) (e : (D : Set X) = (U : Set X) \ E)
    (s : Coeff A.R D) :
    (∃! t : Coeff A.R U, ρ A.R i t = s) ↔ BoundedAlong A U D s := by
  constructor
  · rintro ⟨t,rfl,_⟩
    exact bounded_restriction i t
  intro h
  have hd (x : X) (hx : x ∈ U) (he : x ∉ E) : x ∈ D :=
    (show x ∈ (D : Set X) by rw [e]; exact ⟨hx,he⟩)
  have k (p : X) (hp : p ∈ U) : Off A E p (sectionFn A D s) := by
    obtain ⟨C,hC⟩ := h p hp
    refine ⟨max C 0,le_max_right _ _,?_⟩
    filter_upwards [U.isOpen.eventually_mem hp,hC] with x hx r he
    have hx' := hd x hx he
    refine ⟨sectionFn_hol s hx',?_⟩
    rw [sectionFn_apply _ hx']
    exact (r hx').trans (le_max_left _ _)
  obtain ⟨t,ht,hu⟩ := riemann a hE d n k
  refine ⟨t,?_,?_⟩
  · apply A.ext
    intro x
    have hx : x.val ∈ (U : Set X) \ E := e ▸ x.property
    rw [A.res,ht _ hx.2,sectionFn_apply _ x.property]
  intro r hr
  apply hu
  intro x hx
  have h' := hd _ x.property hx
  rw [sectionFn_apply _ h',← hr,A.res]
end Oka.Grauert.Normalize
