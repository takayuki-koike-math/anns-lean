module

public import Oka.NormalizePartialDescent

/-! Grauert coherence and Riemann extension imply full descent over every normal point. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (h : IsModification u)

namespace IsModification

include h

/-- The proper modification theorem for germs at a normal point.
The source can be non-normal and have exceptional fibres of positive dimension. -/
theorem descends (n : NormalAt A p) : DescendsAt u p := by
  intro r t
  obtain ⟨f,hf,k⟩ := partial_descent u h.proper h.onto t
  obtain ⟨g,hg,l⟩ := n.extend h.target (failure_analytic h.target h.source h.proper u)
    h.dense_descent hf
  have m (y : Y) (hy : j y = p) : g ∘ j =ᶠ[𝓝 y] r := by
    have o : Hol A (j y) g := by rwa [hy]
    apply extension_unique (E := j ⁻¹' descentFailure u) (h.dense_preimage h.dense_descent)
      (pull_hol u o) (t y hy)
    have i : Tendsto j (𝓝 y) (𝓝 p) := hy ▸ h.proper.continuous.tendsto y
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [i.eventually k,i.eventually (eventually_nhdsWithin_iff.mp l)] with z hl hk e
    exact (hk e).trans (hl e z rfl)
  refine ⟨g,hg,?_⟩
  filter_upwards [closed_near (P := fun y => g (j y) = r y) h.proper.isClosedMap m] with x hx y hy
  exact (congrArg g hy).symm.trans (hx y hy)

theorem failure_subset : descentFailure u ⊆ exceptional A :=
  fun _ e n => e (h.descends n)

theorem stalk_surjective (n : NormalAt A p) :
    Function.Surjective (AtPoint.morph p (pullUnit u)) :=
  (h.descends n).surjective

end IsModification
end Oka.Grauert.Normalize
