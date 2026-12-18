module

public import Oka.AnalyticSpaceImageSourceFlat
public import Oka.AnalyticSpaceCoordinatesMorphism
public import Oka.AnalyticSpaceImageEpi

/-! Schematic dominance detects epimorphisms, with a converse for one-point bases. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace ProperImage
variable {W X Y Z : AnalyticSpace}

theorem inclusion_iso (F : ClosedIdeal Y) (t : ∀ y, F.ideal y = ⊥) : IsIso F.inclusion := by
  have b : Function.Surjective F.inclusion.base := fun y =>
    ⟨(⟨y,show F.ideal y ≠ ⊤ by rw [t]; exact bot_ne_top⟩ : F.locus),rfl⟩
  apply OpenImmersion.surjective_iso _ b
  apply (BaseChange.open_iff_flat F.immersion).mpr
  intro z
  apply (BaseChange.flat_iff_bijective F.immersion z).mpr
  exact ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ((F.kernel z).trans (t _)),F.immersion.onto z⟩

theorem epi_of_zero (f : X ⟶ Y) (h : IsProperMap f.base)
    (e : ∀ y, equations f y = ⊥) : Epi f := by
  have : IsIso (inclusion f h) := inclusion_iso (ideal f h) e
  constructor
  intro T a b w
  apply (cancel_epi (inclusion f h)).mp
  apply image_eq f h
  rw [← Category.assoc,← Category.assoc,factorization]
  exact w

theorem global_injective (f : X ⟶ Y) [Epi f] :
    Function.Injective (pull f.lift.σ ⊤) := by
  intro s t e
  let a := fun _ : Unit => s
  let b := fun _ : Unit => t
  have w : f ≫ Coordinates.morphism a = f ≫ Coordinates.morphism b := by
    apply (Coordinates.equivalence X Unit).injective
    funext i
    change Coordinates.tuple (f ≫ Coordinates.morphism a) i =
      Coordinates.tuple (f ≫ Coordinates.morphism b) i
    rw [Coordinates.tuple_comp,Coordinates.tuple_comp,Coordinates.tuple_morphism,
      Coordinates.tuple_morphism]
    exact e
  have c := congrArg Coordinates.tuple ((cancel_epi f).mp w)
  rw [Coordinates.tuple_morphism,Coordinates.tuple_morphism] at c
  exact congrFun c ()

theorem zero_point (f : X ⟶ Y) [Subsingleton Y] [Epi f] (y : Y) :
    equations f y = ⊥ := by
  apply eq_bot_iff.mpr
  intro r hr
  obtain ⟨U,_,p,s,rfl⟩ := StalkRing.repr r (show y ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,h0⟩ := vanishes f p s hr
  have d : V = ⊤ := top_unique fun t _ => (Subsingleton.elim y t) ▸ hv
  subst V
  have k := global_injective f (h0.trans (map_zero _).symm)
  rw [← StalkRing.restrict Y.R i hv,k,map_zero]
  exact Submodule.zero_mem _

theorem point_iff (f : X ⟶ Y) (h : IsProperMap f.base) [Subsingleton Y] :
    Epi f ↔ ∀ y, equations f y = ⊥ :=
  ⟨fun _ => zero_point f,epi_of_zero f h⟩
end ProperImage
end Oka.Grauert.AnalyticSpace
