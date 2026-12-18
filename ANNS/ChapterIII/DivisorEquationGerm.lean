module

public import ANNS.ChapterIII.CartierSeparation

/-! # ANNS III.2.70. A given presentation of a germ spreads to a local equation of the divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Pullback

variable {D E : Divisor R} {φ : T ⟶ R} {F G : Divisor T} {y : T.space} {Z : Opens T.space}

theorem pos_eq {S : Type} [CommRing S] {a b : S}
    (ha : a ∈ S⁰) (hb : b ∈ S⁰) (he : a = b) : positive ha = positive hb := by
  subst b
  rfl

theorem class_lift {a : Sections R.space U} (ha : Regular R a) (p : U) :
    classAt R p (liftUnit ha) = positive (ha p) :=
  congrArg (cl _) (at_lift ha p)

theorem lift_near {f : (M R U)ˣ} (hx : x ∈ U)
    (he : classAt R ⟨x,hx⟩ f = value R x D) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U), Defines D (resUnit i f) := by
  obtain ⟨W,hw,i,j,he'⟩ := near_equal (d := principal R U f) (e := D) hx trivial he
  exact ⟨W,hw,i,he'⟩

theorem represent (h : IsComplexSpace R) {a b : LocalRing R x}
    (ha : a ∈ (LocalRing R x)⁰) (hb : b ∈ (LocalRing R x)⁰)
    (he : positive ha / positive hb = value R x D) :
    ∃ (U : Opens R.space) (hx : x ∈ U) (s t : Sections R.space U)
      (hs : Regular R s) (ht : Regular R t),
      germAt R hx s = a ∧ germAt R hx t = b ∧ Defines D (liftUnit hs / liftUnit ht) := by
  obtain ⟨U,hu,s,hs,es⟩ := extends_coherent h.coherent x ⟨a,ha⟩
  obtain ⟨V,hv,t,ht,et⟩ := extends_coherent h.coherent x ⟨b,hb⟩
  let u := liftUnit (hs.cut_section (show U ⊓ V ≤ U from inf_le_left))
  let v := liftUnit (ht.cut_section (show U ⊓ V ≤ V from inf_le_right))
  have H : classAt R (U := U ⊓ V) ⟨x,⟨hu,hv⟩⟩ (u/v) = value R x D := by
    unfold u v
    rw [map_div,class_lift,class_lift]
    exact (congrArg₂ (· / ·) (pos_eq _ ha ((germ_cut _ _ _).trans es))
      (pos_eq _ hb ((germ_cut _ _ _).trans et))).trans he
  obtain ⟨W,hw,i,hi⟩ := lift_near _ H
  unfold u v at hi
  rw [map_div,lift_cut,lift_cut] at hi
  exact ⟨W,hw,_,_,_,_,(germ_cut _ _ _).trans ((germ_cut _ _ _).trans es),
    (germ_cut _ _ _).trans ((germ_cut _ _ _).trans et),hi⟩

end Pullback

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
