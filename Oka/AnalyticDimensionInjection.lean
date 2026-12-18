module

public import Oka.AnalyticDimensionMap

/-! Holomorphic maps with discrete fibres cannot raise the dimension from target to source. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable {d n : ℕ}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}

theorem discrete_le (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (hp : p ∈ E) (i : MapsTo f E D)
    (l : ∀ᶠ x in 𝓝 p, x ∈ E → f x = f p → x = p) :
    localDim A E p ≤ localDim B D (f p) := by
  have q := AnalyticSets.inter h (analytic_fibre g b (f p))
  have r : localDim A (E ∩ Fiber f (f p)) p ≤ 0 := by
    apply (isolated_iff a q p).mp
    filter_upwards [l] with z u hz
    exact u hz.1 hz.2
  simpa only [add_zero] using (dimension_le a b g h e hp i).trans
    (add_le_add_right r (localDim B D (f p)))

theorem injective_bound (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (i : MapsTo f E D)
    (l : InjOn f E) (t : Bounded B D d) : Bounded A E d :=
  fun _ hp => (discrete_le a b g h e hp i
    (Eventually.of_forall fun _ hx j => l hx hp j)).trans (t _ (i hp))

theorem bounded_map (a : Atlas A) (b : Atlas B) (g : Map A B f)
    (h : AnalyticSubset A E) (e : AnalyticSubset B D) (i : MapsTo f E D)
    (u : Bounded B D d) (l : ∀ y ∈ D, Bounded A (E ∩ Fiber f y) n) :
    Bounded A E (d+n) :=
  fun _ hp => map_bound a b g h e hp i (u _ (i hp)) (l _ (i hp) _ ⟨hp,rfl⟩)
end Oka.Grauert.AnalyticDimension
