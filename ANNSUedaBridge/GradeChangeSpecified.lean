module

public import ANNSUedaBridge.GradeChangeSquare

/-! # ANNS IV.2.5. Invariance along a specified isomorphism of models -/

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
open FormalModules ANNS.ChapterIV
namespace IdealGrade

open LocRingSpC Resolution
attribute [local instance] OpenLift.incl_open
variable {R S T L : LocRingSpC} {A B : ANM}


open ANM

variable {U : Opens A.X.space} {V : Opens B.X.space}
    {e : A.X.restrict U ≅ B.X.restrict V}

/-- Explicit map for the supplied biholomorphism, with no choice of a different
arrow representing the isomorphism class. -/
def alongMatch (h : Matches A B e) (c : A.support ⊆ U) (n : ℕ) :
    (baseChange (finiteMap (h.rep c).arrow 0)).obj (degree B n) ≅ degree A n := by
  let g := into (A.jetIn 0) ((A.jet_centered 0).inside (h.rep c))
  letI : IsIso e.hom.val := ⟨e.inv.val,congrArg (fun v => v.val) e.hom_inv_id,
    congrArg (fun v => v.val) e.inv_hom_id⟩
  letI : LocallyRingedSpace.IsOpenImmersion (e.hom ≫ B.X.inclusion V).val :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (e.hom.val ≫ (B.X.inclusion V).val))
  exact overSquare (A:=A) (B:=B) (A.X.inclusion U) (e.hom ≫ B.X.inclusion V) h g
    (finiteMap (h.rep c).arrow 0)
    (into_comp (A.jetIn 0) ((A.jet_centered 0).inside (h.rep c)))
    (finiteMap_rep 0 (h.rep c)).symm n

/-- A single representative of the prescribed arrow for all degrees. -/
structure MatchingChart (f : A ⟶ B) where
  source : Opens A.X.space
  target : Opens B.X.space
  covers : A.support ⊆ source
  coversTarget : B.support ⊆ target
  iso : A.X.restrict source ≅ B.X.restrict target
  matchesIdeal : Matches A B iso
  represents : (matchesIdeal.rep covers).arrow = f

theorem matching (f : A ⟶ B) [IsIso f] : Nonempty (MatchingChart f) := by
  obtain ⟨U,V,c,d,t,h,r⟩ := (lemma_1_7 f).mp inferInstance
  exact ⟨U,V,c,d,t,h,r⟩

def inChart {f : A ⟶ B} (w : MatchingChart f) (n : ℕ) :
    (baseChange (finiteMap f 0)).obj (degree B n) ≅ degree A n :=
  changeEq (congrArg (fun a => finiteMap a 0) w.represents.symm) (degree B n) ≪≫
    alongMatch w.matchesIdeal w.covers n

/-- The base is the *specified* map of zeroth jets from IV.2.3. -/
def specified (i : A ≅ B) (n : ℕ) :
    (baseChange (finiteIso i 0).hom.hom).obj (degree B n) ≅ degree A n :=
  inChart (matching i.hom).some n

def conormalIso (i : A ≅ B) :
    (baseChange (finiteIso i 0).hom.hom).obj (normalDual B) ≅ normalDual A :=
  specified i 1

end IdealGrade
end ANNS.ChapterIV.SteinLimit
