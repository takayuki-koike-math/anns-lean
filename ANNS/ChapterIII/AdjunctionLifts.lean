module

public import ANNS.ChapterIII.AdjunctionParameter
public import ANNS.ChapterIII.IntersectionWeight
public import ANNS.ChapterIII.DivisorManifoldChart
public import ANNS.ChapterIII.SmoothEquation

/-! # ANNS III.2.145 and Exercise III.3(i). Reduction to a pair of generators of the maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas IsLocalRing KodairaEmbedding
open QuotientCoherence (germAt)
open DefiningIdeal AnalyticGeometry.Codimension SmoothLocus Dimension
open Cartier Cartier.Twist Intersection
variable [T2Space X] [SecondCountableTopology X]
    {x : X} {D : Weil.Divisor A.object}
open scoped ENat

theorem curve_dimension (a : A.Pure 2) {Z : Set X} (ha : Hypersurface A.object Z)
    {n : ℕ} (hn : SmoothLocus.At A.object Z x n) (hx : x ∈ Z) : n = 1 := by
  have he := (formula_162 (example_2_31_i A.manifold) ha.2.1 hx).2
  rw [ha.2.2 x hx,hn.dimension,Dimension.smooth (A.pure_iff.mpr a x)] at he
  have h2 : (1 : Dimension.Value) + n = 2 := by simpa using he
  have hh : 1 + n = 2 := by exact_mod_cast h2
  omega

theorem curve_parameters (a : A.Pure 2) (hd : Intersection.Reduced D)
    (hr : x ∈ Reduction.regularPart A.object (Weil.support D)) :
    ∃ t : Fin 1 → LocalRing A.object x, maximalIdeal (LocalRing A.object x) =
      Ideal.span (range t) ⊔ (idealOf A.manifold hd.effective).atPoint x := by
  have ha := Crossings.support_hypersurface A.manifold hd.effective
  have hx := regularPart_sub ha.2.1 hr
  obtain ⟨n,hn⟩ := regularPart_iff.mp hr
  have he := curve_dimension a ha hn hx
  subst n
  let p : (vanishing A.object (Weil.support D)).base := ⟨x,(support_vanishing ha.2.1).ge hx⟩
  rw [ideal_weight A.manifold hd.effective hr,hd.weight_eq hx,pow_one]
  exact Jacobian.lifts _ p ((at_iff p).mp hn)

theorem curve_equation (a : A.Pure 2) (hd : Intersection.Reduced D)
    (hr : x ∈ Reduction.regularPart A.object (Weil.support D))
    (e : Equation (ofWeil A.manifold D)) (hx : x ∈ e.domain) :
    ∃ t : Fin 1 → LocalRing A.object x, maximalIdeal (LocalRing A.object x) =
      Ideal.span (range t) ⊔ Ideal.span {(germAt A.object hx (Cartier.Twist.coefficient
        (Intersection.effective A.manifold hd.effective) e.defines))} := by
  let h := Intersection.effective A.manifold hd.effective
  open LocalEquation Fractions in
  have hf : Cartier.Defines (ofWeil A.manifold D) (liftUnit (coefficient_regular h e.defines)) := by
    rw [coefficient_unit]
    exact e.defines
  obtain ⟨t,ht⟩ := curve_parameters a hd hr
  exact ⟨t,ht.trans (congrArg (Ideal.span (range t) ⊔ ·) (ideal_equation h _ hf ⟨x,hx⟩))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction