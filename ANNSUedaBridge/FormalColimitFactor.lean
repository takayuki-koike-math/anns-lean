module

public import ANNSUedaBridge.FormalColimitScalars

/-! # ANNS IV.2.25. The induced map restricts to each given leg -/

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

theorem desc_reduction (p : J.base) (n : ℕ) (a : LocalRing s.pt (baseMap s p)) :
    reduction J p n ((desc s).val.stalkMap p a) = pointPull s n p a :=
  reduced_pull s p n a

theorem stalk_factor (p : J.base) (n : ℕ) (a : LocalRing s.pt (baseMap s p)) :
    (projectMap J n).val.stalkMap (centerPoint J n p) ((desc s).val.stalkMap p a) =
      analyticPull s n p a := by
  refine (projectMap_stalk J n (centerPoint J n p) _).trans ?_
  exact (congrArg (analyticStalk J n p) (desc_reduction s p n a)).trans
    (analytic_point s n p a)

theorem fac (n : ℕ) : projectMap J n ≫ desc s = leg s n := by
  symm
  refine maps_equal (f:=leg s n) (g:=projectMap J n ≫ desc s)
    (fun q => base_eq s n (center J n q)) ?_
  intro q
  apply RingHom.ext
  intro a
  refine (stalk_factor s (center J n q) n a).symm.trans ?_
  exact DFunLike.congr_fun
    (pullAt_comp (projectMap J n) (desc s) (projectMap J n ≫ desc s) rfl
      (x:=q) (y:=center J n q) rfl (z:=baseMap s (center J n q)) rfl rfl) a

theorem base_of_fac {u : object J ⟶ s.pt} (h : ∀ n, projectMap J n ≫ u = leg s n)
    (p : J.base) : u.val.base p = baseMap s p :=
  (congrArg (fun a : (thick J 0).object ⟶ s.pt =>
    a.val.base (centerPoint J 0 p)) (h 0)).trans (base_eq s 0 p)

theorem point_of_fac {u : object J ⟶ s.pt} (h : ∀ n, projectMap J n ≫ u = leg s n)
    (p : J.base) (n : ℕ) (a : LocalRing s.pt (baseMap s p)) :
    reduction J p n (pullAt u (base_of_fac s h p) a) = pointPull s n p a := by
  apply (analyticStalk J n p).injective
  rw [analytic_point]
  refine (projectMap_stalk J n (centerPoint J n p) _).symm.trans ?_
  exact DFunLike.congr_fun
    (pullAt_comp _ _ _ (h n) (x:=centerPoint J n p) (y:=p) rfl
      (base_of_fac s h p) (base_eq s n p)) a

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
