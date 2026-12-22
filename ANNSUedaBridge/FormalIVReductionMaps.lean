module

public import ANNSUedaBridge.FormalIVAnalyticFamily

/-! # ANNS IV.2.16. The analytic reductions form a system with the required quotients -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
namespace FormalModules
variable {R : LocRingSpC} {M N P : Sh R} {x : R.space} {U V W : Opens R.space}
variable {n m : ℕ} {I J : Type} [Fintype I] [Fintype J]

open Division

theorem QuotientMap.of_comp (f : M ⟶ N) [Epi f] (g : N ⟶ P) (l : M ⟶ P)
    (e : f ≫ g = l) (q : QuotientMap n l) : QuotientMap n g := by
  have := q.1
  refine ⟨epi_of_epi_fac e,fun y z => ?_⟩
  have t (w : At M y) : atMap g y (atMap f y w) = atMap l y w := by
    rw [← e]
    exact (TensorStalk.pointMap_comp (X := R.space.toRingedSpace) f g w).symm
  have r : (part ((ideal R).atPoint y) (At M y) n).map (atMap f y) =
      part ((ideal R).atPoint y) (At N y) n := by
    rw [map_part,LinearMap.range_eq_top.mpr (at_surjective f y)]
  rw [← r]
  constructor
  · obtain ⟨w,rfl⟩ := at_surjective f y z
    intro k
    exact ⟨w,(q.2 y w).mp ((t w).symm.trans k),rfl⟩
  rintro ⟨w,v,rfl⟩
  exact (t w).trans ((q.2 y w).mpr v)

theorem quotient_imageDown (M : Sh R) (d : n ≤ m) :
    QuotientMap n (imageDown M d) :=
  QuotientMap.of_comp _ _ _ (toStage_down M d)
    ⟨inferInstance,toStage_zero M n⟩

def analyticFamily (M : Sh R) : AnalyticFamily R where
  obj := onStage M
  down d := imageDown M d
  refl i := (imageDown_unique M (le_refl i) (𝟙 _) (Category.comp_id _)).symm
  comp d e := by
    apply imageDown_unique
    rw [← Category.assoc,toStage_down,toStage_down]

theorem analyticFamily_system (M : Sh R) :
    (analyticFamily M).system = analyticSystem M := rfl

theorem analyticFamily_changes (M : Sh R) : (analyticFamily M).Changes :=
  (analyticFamily M).changes_iff.mpr (fun d => quotient_imageDown M d)

end FormalModules

end ANNS.ChapterIV.SteinLimit
