module

public import Oka.AnalyticEqualizerIdeal
public import Oka.AnalyticGermCoordinates
public import Oka.AnalyticStalkLocal

/-! Coordinate equations generate the full equalizer ideal, including at nearby points off the equalizer. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticEqualizer
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize Cartan AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {x : X} {y : Y} {I : Type}
variable {j k : TopCat.of X ⟶ TopCat.of Y} (g : Map A B j) (h : Map A B k)
variable [Fintype I] {Z : Set (I → ℂ)} {u : Y → I → ℂ} {v : (I → ℂ) → Y}

/-- The same coordinates work throughout the common coordinate neighbourhood.
When the images separate, at least one difference is a unit. -/
theorem coordinates (a : Atlas A) (m : Param B Z u v (j x)) (n : Param B Z u v (k x))
    {r : I → baseStalk A x} (hr : ∀ i, Rep A (r i) (fun z => u (j z) i - u (k z) i)) :
    equations g h x = Ideal.span (range r) := by
  by_cases t : j x = k x
  · rw [equations,ite_eq_left t]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro s ⟨f,hf,hs⟩
      obtain ⟨F,hF,e⟩ := (n.represent f).mp hf
      have ej : f =ᶠ[𝓝 (j x)] F ∘ u := by rw [t]; exact e
      refine difference_mem a (u := u ∘ k) (v := u ∘ j) (pull_vector h n.coordinates)
        (congrArg u t) hF hr (hs.congr ?_)
      filter_upwards [(j.hom.continuous.continuousAt (x := x)).eventually ej,
        (k.hom.continuous.continuousAt (x := x)).eventually e] with z hj hk
      exact congrArg₂ (· - ·) hj hk
    · rintro _ ⟨i,rfl⟩
      exact Ideal.subset_span ⟨fun y => u y i,n.coordinates (ContinuousLinearMap.proj i),hr i⟩
  · rw [away g h t]
    symm
    have sep : ∃ i, u (j x) i ≠ u (k x) i := by
      by_contra! q
      exact t (m.left.symm.trans ((congrArg v (funext q)).trans n.left))
    obtain ⟨i,hi⟩ := sep
    have hu := (StalkRing.unit_iff A.trivialThickening a (r i)).mpr
      (by rw [(hr i).eval]; exact sub_ne_zero.mpr hi)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (mem_range_self i)) hu
end Oka.Grauert.AnalyticEqualizer
