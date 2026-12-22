module

public import ANNSUedaBridge.FormalSpaceCocone
public import ANNSUedaBridge.FormalSpaceClosedJets

/-! # ANNS IV.2.25. The common base map and the stalk maps of a cocone -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

variable (s : Cocone (spaces J))

abbrev leg (n : ℕ) : (thick J n).object ⟶ s.pt := s.ι.app n

theorem leg_comp (h : m ≤ n) : JetStage.inclusion J h ≫ leg s n = leg s m :=
  s.w (homOfLE h)

/-- The continuous base map is already determined by the zeroth stage. -/
def baseMap : J.base ⟶ s.pt.space.toTopCat :=
  TopCat.ofHom ⟨fun p => (leg s 0).val.base (centerPoint J 0 p),
    (leg s 0).val.base.hom.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

theorem base_eq (n : ℕ) (p : J.base) :
    (leg s n).val.base (centerPoint J n p) = baseMap s p := by
  have e := congrArg (fun u : (thick J 0).object ⟶ s.pt =>
    u.val.base (centerPoint J 0 p)) (leg_comp s (Nat.zero_le n))
  change (leg s n).val.base ((JetStage.inclusion J _).val.base _) = _ at e
  rw [centerPoint_map] at e
  exact e

/-- Pullback to the analytic stalk of the actual closed subspace. -/
def analyticPull (n : ℕ) (p : J.base) :
    LocalRing s.pt (baseMap s p) →+* LocalRing (thick J n).object (centerPoint J n p) :=
  pullAt (leg s n) (base_eq s n p)

/-- Pullback to the jet quotient of the local ring, for each order. -/
def pointPull (n : ℕ) (p : J.base) :
    LocalRing s.pt (baseMap s p) →+* Jet (J.atPoint p.val) n :=
  (analyticStalk J n p).symm.toRingHom.comp (analyticPull s n p)

theorem analytic_point (n : ℕ) (p : J.base) (a : LocalRing s.pt (baseMap s p)) :
    analyticStalk J n p (pointPull s n p a) = analyticPull s n p a :=
  (analyticStalk J n p).apply_symm_apply _

theorem lower_point (h : m ≤ n) (p : J.base) (a : LocalRing s.pt (baseMap s p)) :
    lower _ h (pointPull s n p a) = pointPull s m p a := by
  apply (analyticStalk J m p).injective
  rw [← induced_truncation,analytic_point,analytic_point]
  exact DFunLike.congr_fun (pullAt_comp _ _ _ (leg_comp s h)
    (centerPoint_map J h p) (base_eq s n p) (base_eq s m p)) a

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
