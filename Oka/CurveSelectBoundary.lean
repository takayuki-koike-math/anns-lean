module

public import Oka.CurveSelectPunctured
public import Oka.AnalyticSpaceOpenSpace

/-! Detection of closed constructible sets in arbitrary analytic spaces by germs of one-dimensional normal analytic spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 125000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

def tests (X : AnalyticSpace) (S : Set X) : Prop :=
  ∀ (Z : AnalyticSpace) (j : Z ⟶ X) (z : Z), NormalPoint Z z →
    (∀ᶠ w in 𝓝[≠] z, j.base w ∈ S) → j.base z ∈ S

include H in
theorem stein_selection (a : OnCompacts X S) (v : p ∈ closure S) (l : p ∉ S) :
    ∃ (Z : AnalyticSpace) (j : Z ⟶ X) (z : Z), NormalPoint Z z ∧ j.base z = p ∧
      ∀ᶠ w in 𝓝[≠] z, j.base w ∈ S := by
  obtain ⟨C,g,b,d,e⟩ := constructible_slice H a v l
  obtain ⟨Z,j,z,u,r,t,h⟩ := closed_lift g b d
  refine ⟨Z,j,z,u,r,?_⟩
  have c : Tendsto j.base (𝓝[≠] z) (𝓝 p) :=
    r ▸ (j.base.hom.continuous.continuousAt (x := z)).continuousWithinAt
  filter_upwards [h,c.eventually e] with x w f using f (t x) w

theorem selection (a : OnCompacts X S) (v : p ∈ closure S) (l : p ∉ S) :
    ∃ (Z : AnalyticSpace) (j : Z ⟶ X) (z : Z), NormalPoint Z z ∧ j.base z = p ∧
      ∀ᶠ w in 𝓝[≠] z, j.base w ∈ S := by
  obtain ⟨V,_,u,r⟩ := X.atlas p ⊤ trivial
  let x : V := ⟨p,u⟩
  let k := OpenPart.inclusion (X := X) V
  have y : x ∈ closure (Subtype.val ⁻¹' S : Set V) := by
    rw [mem_closure_iff_frequently] at v ⊢
    change ∃ᶠ w in 𝓝 x.val, w ∈ S at v
    rw [← V.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x,frequently_map] at v
    exact v
  obtain ⟨Z,j,z,t,b,h⟩ := stein_selection (X := OpenPart.space V) r
    (OnCompacts.preimage k a) (p := x) y l
  exact ⟨Z,j ≫ k,z,t,congrArg k.base b,h⟩

theorem analytic_iff (a : OnCompacts X S) :
    AnalyticSubset X.A S ↔ tests X S := by
  constructor
  · intro h Z j z u v
    have := u.punctured
    exact h.closed.mem_of_tendsto (j.base.hom.continuous.continuousAt.continuousWithinAt) v
  · intro h
    apply a.closed
    apply isClosed_of_closure_subset
    intro x v
    by_contra l
    obtain ⟨Z,j,z,w,b,k⟩ := selection a v l
    exact l (b ▸ h Z j z w k)
end Oka.Grauert.AnalyticSpace.CurveSelection
