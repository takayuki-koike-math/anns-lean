module

public import ANNSUedaBridge.GradeChangeGerms

/-! # ANNS IV.2.5. The comparison over a common open neighborhood -/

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


def openIdealIso (f : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion f.val]
    (J : DefiningIdeal R) :
    (baseChange f).obj J.asModule ≅ (extendIdeal f J).asModule := by
  have k (x : T.space) := pullIdeal_bijective f J x (openStalk f x).bijective
  have : Mono (pullIdeal f J) :=
    (TensorStalk.mono_iff (X:=T.space.toRingedSpace) _).mpr (fun x => (k x).1)
  have : Epi (pullIdeal f J) :=
    (TensorStalk.epi_iff (X:=T.space.toRingedSpace) _).mpr (fun x => (k x).2)
  have : IsIso (pullIdeal f J) := isIso_of_mono_of_epi _
  exact asIso (pullIdeal f J)

def via (g : L ⟶ T) (a : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion a.val]
    (J : DefiningIdeal R) (n : ℕ) :
    (baseChange (g ≫ a)).obj (powerIdeal J n).asModule ≅
      (baseChange g).obj (powerIdeal (extendIdeal a J) n).asModule :=
  (changeComp g a).app _ ≪≫
    (baseChange g).mapIso (openIdealIso a (powerIdeal J n) ≪≫
      eqToIso (congrArg DefiningIdeal.asModule (ANM.extend_power a J n)))

def changeEq {f g : L ⟶ R} (e : f = g) (M : Sh R) :
    (baseChange f).obj M ≅ (baseChange g).obj M :=
  eqToIso (congrArg (fun v => (baseChange v).obj M) e)

def degreeBase (A : ANM) (n : ℕ) :
    (baseChange (A.jetIn 0)).obj (powerIdeal A.I n).asModule ≅ degree A n :=
  Iso.refl _

/-- A common neighborhood with its two open immersions; the defining
ideal on it is the same from either side. -/
def overSquare (a : T ⟶ A.X) (b : T ⟶ B.X) [LocallyRingedSpace.IsOpenImmersion a.val]
    [LocallyRingedSpace.IsOpenImmersion b.val] (m : extendIdeal b B.I = extendIdeal a A.I)
    (g : (A.jet 0).obj ⟶ T) (u : (A.jet 0).obj ⟶ (B.jet 0).obj)
    (ha : g ≫ a = A.jetIn 0) (hb : g ≫ b = u ≫ B.jetIn 0) (n : ℕ) :
    (baseChange u).obj (degree B n) ≅ degree A n :=
  (baseChange u).mapIso (degreeBase B n).symm ≪≫
    ((changeComp u (B.jetIn 0)).app (powerIdeal B.I n).asModule).symm ≪≫
    changeEq hb.symm (powerIdeal B.I n).asModule ≪≫
    via g b B.I n ≪≫
    eqToIso (congrArg (fun I => (baseChange g).obj (powerIdeal I n).asModule) m) ≪≫
    (via g a A.I n).symm ≪≫
    changeEq ha (powerIdeal A.I n).asModule ≪≫ degreeBase A n

end IdealGrade
end ANNS.ChapterIV.SteinLimit
