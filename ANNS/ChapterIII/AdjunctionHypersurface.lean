module

public import ANNS.ChapterIII.AdjunctionReduced
public import ANNS.ChapterIII.IntersectionComponents

/-! # ANNS III.2.145 and Exercise III.3(i). The reduced divisor of a hypersurface without a compactness hypothesis -/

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


open Components Weil AnalyticGeometry.Codimension
variable {Z : Set R.space} (h : Hypersurface R Z)

def prime (h : Hypersurface R Z) (P : components R Z) : Component R :=
  ⟨P.val,component_prime (example_2_31_i h.1) (constant_manifold h.1)
    h.2.1 h.2.2 P.property⟩

def reducedDivisor (h : Hypersurface R Z) : Weil.Divisor R := by
  refine ⟨fun P => if P.val ∈ components R Z then 1 else 0,?_⟩
  intro x
  obtain ⟨U,hu,hf⟩ := Components.locally_finite (example_2_31_i h.1) h.2.1 x
  refine ⟨U,hu,(hf.image (prime h)).subset ?_⟩
  rintro P ⟨hn,hp⟩
  have he : P.val ∈ components R Z := by_contra fun he => hn (ite_eq_right he)
  exact ⟨⟨P.val,he⟩,hp,rfl⟩

theorem reducedDivisor_coeff (P : Component R) :
    (reducedDivisor h).val P = if P.val ∈ components R Z then 1 else 0 := rfl

theorem reduced : Intersection.Reduced (reducedDivisor h) := by
  intro P hp
  rw [reducedDivisor_coeff] at hp ⊢
  exact ite_eq_left (by_contra fun he => hp (ite_eq_right he))

theorem support_eq : Weil.support (reducedDivisor h) = Z := by
  ext x
  constructor
  · rintro ⟨P,hn,hp⟩
    rw [reducedDivisor_coeff] at hn
    have he : P.val ∈ components R Z := by_contra fun he => hn (ite_eq_right he)
    exact he.1.2.2 hp
  intro hx
  obtain ⟨P,hp,he⟩ := mem_sUnion.mp ((Components.cover (example_2_31_i h.1) h.2.1).ge hx)
  refine ⟨prime h ⟨P,hp⟩,?_,he⟩
  rw [reducedDivisor_coeff,ite_eq_left (show (prime h ⟨P,hp⟩).val ∈ components R Z from hp)]
  exact one_ne_zero

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction