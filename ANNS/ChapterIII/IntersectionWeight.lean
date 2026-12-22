module

public import ANNS.ChapterIII.IntersectionIdealPower
public import ANNS.ChapterIII.IntersectionSmoothPrime
public import ANNS.ChapterIII.CrossingDivisor

/-! # ANNS III.2.143. Multiplicity of a smooth divisor branch and the corresponding power of its reduced ideal -/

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

open Cartier Cartier.Twist
variable (h : IsComplexManifold R) {D : Weil.Divisor R} (hd : Weil.Effective D)

def weight (D : Weil.Divisor R) (x : R.space) : ℕ :=
  if p : x ∈ Weil.support D then (D.val (Classical.choose p)).toNat else 0

theorem weight_pos (hx : x ∈ Weil.support D) (hd : Weil.Effective D) : 0 < weight D x := by
  rw [weight,dite_eq_left hx]
  have h₁ := (Classical.choose_spec hx).1
  have h₂ := hd (Classical.choose hx)
  omega

def Reduced (D : Weil.Divisor R) : Prop := ∀ P,D.val P ≠ 0 → D.val P = 1

theorem Reduced.weight_eq (hr : Reduced D) (hx : x ∈ Weil.support D) : weight D x = 1 := by
  rw [weight,dite_eq_left hx,hr _ (Classical.choose_spec hx).1]
  rfl

theorem Reduced.effective (hr : Reduced D) : Weil.Effective D := by
  intro P
  by_cases he : D.val P = 0
  · exact he.ge
  exact (hr P he).symm ▸ (show (0:ℤ) ≤ 1 by decide)

theorem ideal_weight (hr : x ∈ Reduction.regularPart R (Weil.support D)) :
    (idealOf h hd).atPoint x =
      (vanishing R (Weil.support D)).atPoint x ^ weight D x := by
  have ha := Crossings.support_hypersurface h hd
  have hx := SmoothLocus.regularPart_sub ha.2.1 hr
  let P := Classical.choose hx
  have hp : D.val P ≠ 0 ∧ x ∈ P.val := Classical.choose_spec hx
  have hs : P.val ⊆ Weil.support D := fun y hy => ⟨P,hp.1,hy⟩
  rw [weight,dite_eq_left hx,smooth_ideal ha hr hs hp.2]
  apply sole_power h hd P hp.2
  intro Q hn hq
  exact unique_prime ha hr (P:=Q) (fun _ hy => ⟨Q,hn,hy⟩) hq hs hp.2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection