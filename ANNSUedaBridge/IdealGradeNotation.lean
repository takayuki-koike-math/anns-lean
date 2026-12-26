module

public import ANNSUedaBridge.IdealGradeComparison

/-! # ANNS IV.2.5. Notation -/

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

variable {R : LocRingSpC}

abbrev degree (A : ANM) (n : ℕ) : Sh (A.jet 0).obj := piece A.I n

abbrev normalDual (A : ANM) : Sh (A.jet 0).obj := degree A 1

abbrev onCenter (A : ANM) (n : ℕ) :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0}
    (sameCenter (R:=A.X) (A.jet_support 0))).obj
      ((additive (A.jet 0).obj).obj (degree A n))

def incl (R : LocRingSpC) (S : Set R.space) : TopCat.of S ⟶ R.space.toTopCat :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

def transportBack {S T : Set R.space} (h : S = T)
    (F : (TopCat.of S).Sheaf AddCommGrpCat.{0}) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{0} (incl R T)).obj
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0} (incl R S)).obj F) ≅
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (sameCenter (R:=R) h)).obj F := by
  subst T
  exact OnSupport.returnIso (j:=incl R S) Topology.IsInducing.subtypeVal F

/-- The inverse image in IV.2.5 is taken along the inclusion of the reduced
center. Transport of the underlying additive sheaf does not reduce its scalars. -/
def centerIso (A : ANM) (n : ℕ) :
    (invImage A.radical).obj ((additive A.X).obj (quotient A.I n)) ≅ onCenter A n :=
  (invImage A.radical).mapIso ((additive A.X).mapIso (pushIso A.I n)) ≪≫
    transportBack (R:=A.X) (A.jet_support 0) ((additive (A.jet 0).obj).obj (degree A n))

theorem notation_2_5 (A : ANM) :
    (∀ n, Coherent (degree A n)) ∧ Coherent (normalDual A) ∧
    Nonempty (degree A 0 ≅ ringModule (A.jet 0).obj) ∧
    ∀ n, Nonempty ((invImage A.radical).obj ((additive A.X).obj (quotient A.I n)) ≅
      onCenter A n) :=
  ⟨coherent A.I A.complex A.coherent,coherent A.I A.complex A.coherent 1,
    ⟨zeroIso A.I⟩,fun n => ⟨centerIso A n⟩⟩

end IdealGrade
end ANNS.ChapterIV.SteinLimit
