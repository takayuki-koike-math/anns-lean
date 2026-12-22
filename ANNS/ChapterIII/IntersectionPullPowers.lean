module

public import ANNS.ChapterIII.IntersectionReadPower

/-! # ANNS III.2.143. Pulling back an effective divisor by testing the mapped ideal at each curve point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

open Cartier Cartier.Twist Cartier.Pullback
open QuotientCoherence (germAt)
variable (h : IsComplexManifold R) (k : IsComplexManifold T) (b : PureDim T 1)
    {D : Weil.Divisor R} (hd : Weil.Effective D) (f : T ⟶ R) (w : T.space → ℕ)

def HasPowers : Prop :=
  ∀ y, Ideal.map (sharp f y) ((idealOf h hd).atPoint (f.val.base y)) =
    maximalIdeal (LocalRing T y) ^ w y

include k b w in
theorem can_pull (hs : HasPowers h hd f w) : CanPull f (ofWeil h D) := by
  apply (effective_criterion (effective h hd)).mpr
  intro U a ha he y
  let _ := ((corollary_2_5 k).2 y.val).2.1
  apply mem_nonZeroDivisors_of_ne_zero
  rw [germ_read]
  have hm := hs y.val
  rw [idealOf,ideal_equation (effective h hd) ha he ⟨_,y.property⟩,
    Ideal.map_span,Set.image_singleton] at hm
  intro hz
  apply power_ne k b y.val (w y.val)
  rw [← hm,Ideal.span_singleton_eq_bot]
  exact hz

theorem orders (hs : HasPowers h hd f w) :
    ∃ E : Weil.Divisor T, Weil.Effective E ∧
      restrictLine f (lineOf h D) = lineOf k E ∧
      Weil.support E = f.val.base ⁻¹' Weil.support D ∧
      ∀ y, CurveIndex.order k b E y = (w y : ℤ) := by
  let H := isPull (example_2_31_i h) (example_2_31_i k) (can_pull h k b hd f w hs)
  let hd' := effective h hd
  let he := H.effective hd'
  refine ⟨_,(effective_compare k _).mp he,restrict_weil h k D H,?_,fun y => ?_⟩
  · rw [← support_weil k he,H.support hd',support_weil h hd',toWeil_ofWeil]
  · exact read_power k b y he ((H.ideal_map hd' y).trans (hs y))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection