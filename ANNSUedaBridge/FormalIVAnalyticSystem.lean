module

public import ANNSUedaBridge.FormalIVFormalComplete

/-! # ANNS IV.2.16. Canonical compatibility of the analytic reductions with the quotient system -/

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

open ClosedFormal.Adic

def imageDown (M : Sh R) (d : n ≤ m) : imageStage M m ⟶ imageStage M n :=
  (stageIso M m).inv ≫ transition M d ≫ (stageIso M n).hom

theorem toStage_down (M : Sh R) (d : n ≤ m) :
    toStage M m ≫ imageDown M d = toStage M n := by
  rw [imageDown,← Category.assoc,stageIso_inv,← Category.assoc]
  exact (congrArg (fun f : M ⟶ level M n => f ≫ (stageIso M n).hom)
    (Powers.proj_down _ _ d)).trans (stageIso_hom M n)

theorem imageDown_unique (M : Sh R) (d : n ≤ m) (f : imageStage M m ⟶ imageStage M n)
    (e : toStage M m ≫ f = toStage M n) : f = imageDown M d :=
  (cancel_epi (toStage M m)).mp (e.trans (toStage_down M d).symm)

def analyticSystem (M : Sh R) : StageSystem R where
  obj n := imageStage M n.unop
  map f := imageDown M f.unop.le
  map_id n := (imageDown_unique M (le_refl _) (𝟙 _) (Category.comp_id _)).symm
  map_comp f g := by
    symm
    apply imageDown_unique
    rw [← Category.assoc,toStage_down,toStage_down]

def systemIso (M : Sh R) : reductions M ≅ analyticSystem M :=
  NatIso.ofComponents (fun n => stageIso M n.unop) fun {i j} d => by
    change transition M d.unop.le ≫ (stageIso M j.unop).hom =
      (stageIso M i.unop).hom ≫ imageDown M d.unop.le
    rw [imageDown,← Category.assoc,Iso.hom_inv_id,Category.id_comp]

def analyticCompare (M : Sh R) : M ⟶ limit (analyticSystem M) :=
  compare (ideal R) M ≫ (lim.mapIso (systemIso M)).hom

theorem analyticCompare_leg (M : Sh R) (n : ℕ) :
    analyticCompare M ≫ Sequence.leg (analyticSystem M) n = toStage M n := by
  change (compare (ideal R) M ≫ limMap (systemIso M).hom) ≫ limit.π _ (op n) = _
  rw [Category.assoc,limMap_π,← Category.assoc,compare_proj]
  exact stageIso_hom M n

theorem analytic_complete (h : IsFormal R) (k : Coherent M) : IsIso (analyticCompare M) := by
  have := iso_compare h k
  unfold analyticCompare
  infer_instance

end FormalModules

end ANNS.ChapterIV.SteinLimit
