module

public import Oka.CurveSelectImage

/-! Disc criteria for closure and analyticity, and pointwise inequalities for constructible data. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

theorem closure_disc (a : OnCompacts X S) (l : p ∉ S) :
    p ∈ closure S ↔ ∃ γ : disc ⟶ X, γ.base center = p ∧ ∀ z, z ≠ center → γ.base z ∈ S := by
  refine ⟨fun v => disc_selection a v l,?_⟩
  rintro ⟨γ,rfl,h⟩
  have := punctured center
  apply isClosed_closure.mem_of_tendsto
    (γ.base.hom.continuous.continuousAt.continuousWithinAt (s := {center}ᶜ))
  filter_upwards [self_mem_nhdsWithin] with z w using subset_closure (h z w)

theorem disc_analytic_iff (a : OnCompacts X S) :
    AnalyticSubset X.A S ↔ ∀ γ : disc ⟶ X, (∀ z, z ≠ center → γ.base z ∈ S) →
      γ.base center ∈ S := by
  constructor
  · intro h γ u
    by_contra l
    exact l (h.closed.closure_subset ((closure_disc a l).mpr ⟨γ,rfl,u⟩))
  · intro h
    apply a.closed
    apply isClosed_of_closure_subset
    intro x v
    by_contra l
    obtain ⟨γ,rfl,k⟩ := disc_selection a v l
    exact l (h γ k)

variable {D : Type} {J : X → D}

/-- A test at the origin only. A frequently true condition on the punctured disc suffices. -/
def discTest (J : X → D) (R : D → D → Prop) (p : X) : Prop :=
  ∀ γ : disc ⟶ X, γ.base center = p → ∃ᶠ z in 𝓝[≠] center, R (J (γ.base z)) (J p)

theorem eventual_iff_disc (a : Stratified X J) (R : D → D → Prop) (r : R (J p) (J p)) :
    (∀ᶠ x in 𝓝 p, R (J x) (J p)) ↔ discTest J R p := by
  constructor
  · intro e γ b
    have := punctured center
    have v : Tendsto γ.base (𝓝[≠] center) (𝓝 p) :=
      b ▸ γ.base.hom.continuous.continuousAt.continuousWithinAt
    exact (v.eventually e).frequently
  · intro h
    by_contra e
    have u : p ∈ closure {x | ¬R (J x) (J p)} := by
      rw [mem_closure_iff_frequently]
      exact (not_eventually.mp e)
    obtain ⟨γ,b,t⟩ := disc_selection (a.test (fun x => ¬R x (J p))) u (fun g => g r)
    exact h γ b ((eventually_mem_nhdsWithin).mono t)
end Oka.Grauert.AnalyticSpace.CurveSelection
