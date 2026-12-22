module

public import ANNSUedaBridge.FiniteModelGlobal
public import ANNSUedaBridge.FiniteJetCenter

/-! # ANNS IV.2.1, 3. The defining quotient on the center and the induced maps there -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

open JetStage
variable {m n : ℕ}

/-- The quotient sheaf of the chosen jet on the fixed support. -/
def jetSheaf (A : ANM) (n : ℕ) :
    (TopCat.Sheaf.pushforward CommRingCat
      (sameCenter (R:=A.X) (A.jet_support n))).obj (thick A.I n).sheaf ≅
        JetStage.sheaf A.I n A.radical.support :=
  (TopCat.Sheaf.pushforward CommRingCat _).mapIso (quotientSheaf A.I n).symm ≪≫
    transport A.I n (A.jet_support n)

theorem jet_le_radical (A : ANM) (n : ℕ) : Below (thick A.I n) A.radical := by
  intro p
  rw [thick,power_at]
  exact (Ideal.pow_le_self (by omega : n+1 ≠ 0)).trans (A.ideal_below_radical p)

def centerToJet (A : ANM) (n : ℕ) : A.center ⟶ (A.jet n).obj :=
  (thick A.I n).lift A.radical.inclusionMap
    ((A.jet_le_radical n).kills (IteratedQuotient.vanishes_self _))

theorem centerToJet_over (A : ANM) (n : ℕ) :
    A.centerToJet n ≫ A.jetIn n = A.radical.inclusionMap :=
  (thick A.I n).lift_comp _ _

theorem centerToJet_natural (f : A ⟶ B) (n : ℕ) :
    A.centerToJet n ≫ finiteMap f n = centerMap f ≫ B.centerToJet n := by
  apply (cancel_mono (B.jetIn n)).mp
  rw [Category.assoc,finiteMap_over,← act_pre,Category.assoc,B.centerToJet_over n,centerMap_comp]
  exact act_congr _ _ _ (A.centerToJet_over n)

def centerIn (n : ℕ) : centerFunctor ⟶ proposition_2_3 n ⋙ CpxSp.inclusion where
  app A := A.centerToJet n
  naturality _ _ f := (centerToJet_natural f n).symm

end ANM
end
end ANNS.ChapterIV