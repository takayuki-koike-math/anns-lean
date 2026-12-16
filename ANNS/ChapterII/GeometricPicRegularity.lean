module

public import ANNS.ChapterII.GeometricPicUnits

/-! # ANNS II.3.104. The sheafified local test agrees with continuity and manifold smoothness on the open subset. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

def ambient (f : U → ℂ) (x : S) : ℂ := if h : x ∈ U then f ⟨x,h⟩ else 0

theorem ambient_apply (f : U → ℂ) (x : U) : ambient f x.val = f x := dite_eq_left x.property

theorem continuous_section (f : U → ℂ) : f ∈ (Functions.continuous S).ring U ↔ Continuous f := by
  refine ⟨fun hf ↦ GeometricDescent.continuous_value (B := Functions.continuous S) ⟨f,hf⟩,fun hf ↦ ?_⟩
  have h : ContinuousOn (ambient f) U := by
    rw [continuousOn_iff_continuous_domRestrict,show (U : Set S).domRestrict (ambient f) = f from
      funext (ambient_apply f)]
    exact hf
  exact TopCat.PrelocalPredicate.sheafifyOf (P := (Functions.continuous S).represents)
    ⟨ambient f,fun x ↦ ⟨h.continuousAt (U.isOpen.mem_nhds x.property),ambient_apply f x⟩⟩

theorem continuous_matches (S : TopCat.{0}) :
    Matches (Functions.continuous S) (ExponentialSequence.continuousValues S UnitGroup) := by
  intro U f
  rw [continuous_section]
  change Continuous (fun x ↦ (f x).toMul) ↔ _
  refine ⟨fun h ↦ (Units.continuous_iff.mp h).1,fun hc ↦ Units.continuous_iff.mpr ⟨hc,?_⟩⟩
  simpa only [Units.val_inv_eq_inv_val] using! (hc.inv₀ (fun x ↦ (f x).toMul.ne_zero))

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]

theorem smooth_section (f : U → ℂ) :
    f ∈ (smoothRing H S).ring U ↔ ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ f := by
  have he : ambient f ∘ (Subtype.val : U → S) = f := funext (ambient_apply f)
  have hi (x : U) : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ f x ↔
      ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ (ambient f) x.val := by
    have ht : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ (ambient f ∘ (Subtype.val : U → S)) x ↔
        ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ (ambient f) x.val := contMDiffAt_subtype_iff
    rwa [he] at ht
  constructor
  · intro hf x
    exact (hi x).mpr (GeometricDescent.smooth_value ⟨f,hf⟩ (ambient f)
      (fun y ↦ (ambient_apply f y).symm) x.val x.property)
  · intro h
    exact TopCat.PrelocalPredicate.sheafifyOf (P := (smoothRing H S).represents)
      ⟨ambient f,fun x ↦ ⟨(hi x).mp (h x),ambient_apply f x⟩⟩

theorem smooth_matches (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (S : TopCat.{0}) [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S] :
    Matches (smoothRing H S) (SmoothExponentialSequence.smoothUnits H S) :=
  fun _ f ↦ (smooth_section (H := H) (fun x ↦ (f x).toMul.val)).symm

end ANNS.ChapterII.Ringed.GeometricPic
