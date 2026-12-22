module

public import ANNSUedaBridge.FiniteJetPullback

/-! # ANNS IV.2.4. The closed embeddings induce exactly the truncations in the limit diagram -/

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


def centerPoint (J : DefiningIdeal R) (n : ℕ) (p : J.base) : (thick J n).base :=
  ⟨p.val,(thick_support J n).ge p.property⟩

theorem centerPoint_map (J : DefiningIdeal R) (h : m ≤ n) (p : J.base) :
    (inclusion J h).val.base (centerPoint J m p) = centerPoint J n p := by
  rw [inclusion_base]
  rfl

def analyticStalk (J : DefiningIdeal R) (n : ℕ) (p : J.base) :
    Jet (J.atPoint p.val) n ≃+* LocalRing (thick J n).object (centerPoint J n p) :=
  (coincide J n (centerPoint J n p)).trans ((thick J n).stalkQuotient (centerPoint J n p))

theorem induced_truncation (J : DefiningIdeal R) (h : m ≤ n) (p : J.base)
    (a : Jet (J.atPoint p.val) n) :
    pullAt (inclusion J h) (centerPoint_map J h p) (analyticStalk J n p a) =
      analyticStalk J m p (lower _ h a) := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun (pullAt_comp _ _ _ (inclusion_over J h)
    (centerPoint_map J h p) (show (thick J n).inclusionMap.val.base (centerPoint J n p) = p.val from rfl)
    rfl) t

open TopCat.Presheaf

theorem transition_value (J : DefiningIdeal R) (h : m ≤ n) (p : C)
    (a : (presheaf J n C).stalk p) :
    stalkEquiv J m p (((stalkFunctor (X:=TopCat.of C) CommRingCat p).map
      (transition J C h).hom) a) = lower _ h (stalkEquiv J n p a) := by
  obtain ⟨U,u,s,rfl⟩ := (presheaf J n C).exists_germ_eq a
  refine (congrArg (stalkEquiv J m p) (stalkFunctor_map_germ_apply U p u (transition J C h).hom s)).trans ?_
  exact (value_germ J m p u (recut J h U s)).trans
    (congrArg (lower _ h) (value_germ J n p u s).symm)

theorem transitions_agree (J : DefiningIdeal R) (h : m ≤ n) (p : J.base)
    (a : (presheaf J n J.support).stalk p) :
    pullAt (inclusion J h) (centerPoint_map J h p)
      (analyticStalk J n p (stalkEquiv J n p a)) =
    analyticStalk J m p (stalkEquiv J m p
      (((stalkFunctor (X:=J.base) CommRingCat p).map (transition J J.support h).hom) a)) := by
  rw [induced_truncation,transition_value]

end JetStage
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
