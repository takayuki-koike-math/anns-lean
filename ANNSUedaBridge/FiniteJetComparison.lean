module

public import ANNSUedaBridge.FiniteJetStalk

/-! # ANNS IV.2.21–22. The map from the stalk of the limit to each finite stalk is canonical and onto -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change
variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
  {x : R.space} {m n : ℕ}

open Tower
namespace JetStage


variable {B A : Opens R.space}

open TopCat.Presheaf

def atStalk (J : DefiningIdeal R) (n : ℕ) (p : C) :
    (Model.presheaf J C).stalk p →+* (presheaf J n C).stalk p :=
  ((stalkFunctor (X:=TopCat.of C) CommRingCat p).map (projection J C n).hom).hom

theorem atStalk_germ (J : DefiningIdeal R) (n : ℕ) (p : C) (h : p ∈ U) (s : Model.Sec J U) :
    atStalk J n p ((Model.presheaf J C).germ U p h s) =
      (presheaf J n C).germ U p h (truncate J n U s) :=
  stalkFunctor_map_germ_apply U p h (projection J C n).hom s

theorem compare_finite (J : DefiningIdeal R) (n : ℕ) (p : C)
    (a : (Model.presheaf J C).stalk p) :
    stalkEquiv J n p (atStalk J n p a) = level _ n ((Model.value J p).hom a) := by
  obtain ⟨U,h,s,rfl⟩ := (Model.presheaf J C).exists_germ_eq a
  rw [atStalk_germ,Model.value_germ]
  exact value_germ J n p h (truncate J n U s)

theorem analytic_projection (J : DefiningIdeal R) (n : ℕ) (p : C)
    (a : LocalRing R p.val) :
    stalkEquiv J n p (atStalk J n p (Model.entry J p a)) =
      Tower.take (J.atPoint p.val) n a := by
  rw [compare_finite,Model.value_entry]
  rfl

theorem projection_surjective (J : DefiningIdeal R) (n : ℕ) (p : C) :
    Surjective (atStalk J n p) := by
  intro b
  obtain ⟨a,h⟩ := Ideal.Quotient.mk_surjective (stalkEquiv J n p b)
  exact ⟨Model.entry J p a,(stalkEquiv J n p).injective
    ((analytic_projection J n p a).trans h)⟩

theorem canonical_characterization (J : DefiningIdeal R) (p : C)
    (a : (Model.presheaf J C).stalk p) (v : Tower.Limit (J.atPoint p.val)) :
    (Model.value J p).hom a = v ↔ ∀ n, stalkEquiv J n p (atStalk J n p a) = level _ n v := by
  simp only [compare_finite]
  exact ⟨fun e _ => congrArg _ e,Tower.ext⟩

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
