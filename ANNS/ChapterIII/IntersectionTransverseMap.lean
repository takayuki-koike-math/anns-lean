module

public import ANNS.ChapterIII.IntersectionRegularMap
public import ANNS.ChapterIII.IntersectionConormal

/-! # ANNS III.2.143. Local intersection weights on the whole preimage, including points off the divisor -/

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

open Cartier.Pullback Cartier.Puncture Components
variable (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2)
    (r : Sources R Z) (P : components R Z)

variable {D : Weil.Divisor R} (hd : Weil.Effective D)
    (t : Transverse R Z (Weil.support D))

theorem term_mem (y : (term c h b r P).Y) :
    (term c h b r P).toFun y ∈ P.val :=
  (term_range c h b r P).le (mem_range_self y)

include t in
theorem term_regular {y : (term c h b r P).Y}
    (hy : (term c h b r P).toFun y ∈ Weil.support D) : y ∈ (r P).good :=
  (r P).good_iff.mpr (smooth_term c h b r P
    (t _ ⟨P.property.1.2.2 (term_mem c h b r P y),hy⟩).1)

include t in
theorem term_injective :
    InjOn (term c h b r P).toFun ((term c h b r P).toFun ⁻¹' Weil.support D) := by
  intro y hy z hz he
  let a : (r P).good := ⟨y,term_regular c h b r P t hy⟩
  let d : (r P).good := ⟨z,term_regular c h b r P t hz⟩
  have e : a = d := (r P).good_embedding.injective he
  exact congrArg Subtype.val e

include t in
theorem term_powers :
    HasPowers h hd (term c h b r P).map (weight D ∘ (term c h b r P).toFun) := by
  let B := term c h b r P
  intro y
  change Ideal.map (sharp B.map y) ((idealOf h hd).atPoint (B.toFun y)) =
    maximalIdeal (LocalRing B.atlas.object y) ^ weight D (B.toFun y)
  by_cases hx : B.toFun y ∈ Weil.support D
  · have hi : B.toFun y ∈ Z ∩ Weil.support D :=
      ⟨P.property.1.2.2 (term_mem c h b r P y),hx⟩
    have hl := t.slice h (Weil.analytic_support (example_2_31_i h) D) B.map y hi
      (surj_term c h b r P y (t _ hi).1) (ker_term c h b r P y)
    rw [ideal_weight h hd (t _ hi).2.1,Ideal.map_pow]
    exact congrArg (· ^ weight D (B.toFun y)) hl
  have hz : (idealOf h hd).atPoint (B.toFun y) = ⊤ := by
    by_contra hn
    exact hx ((ideal_support_eq h hd).le ((idealOf h hd).mem_support.mpr hn))
  rw [hz,Ideal.map_top,weight,dite_eq_right hx,pow_zero,Ideal.one_eq_top]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection