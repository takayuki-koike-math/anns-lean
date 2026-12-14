module

public import ANNS.ChapterI.MonoAbelian
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Analysis.Complex.Circle

/-! # I.7.36 — flat complex line bundles with unitary or general linear structure group
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Flat

open ANNS.AlgebraicTopology

scoped instance circle_faithful : FaithfulSMul Circle ℂ where
  eq_of_smul_eq_smul {g h} a := by
    apply Subtype.ext
    have h' : (g : ℂ) * 1 = (h : ℂ) * 1 := a 1
    simpa only [mul_one] using h'

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] (b : X) (h : SimpleNeighborhoods X)

/-- Flat unitary lines classified by the monodromy of the unit-circle fibers. -/
def lemma_7_36_unitary : Classes X Circle ℂ ≃ (Pi1 X b →* Circle) := abelian b Circle ℂ h

def lemma_7_36_unitary_H1 : Classes X Circle ℂ ≃ SingularCohomology X (Additive Circle) 1 :=
  remark_7_32 b Circle ℂ h

/-- Flat complex lines classified by the monodromy on the nonzero vectors. -/
def lemma_7_36_complex : Classes X ℂˣ ℂ ≃ (Pi1 X b →* ℂˣ) := abelian b ℂˣ ℂ h

def lemma_7_36_complex_H1 : Classes X ℂˣ ℂ ≃ SingularCohomology X (Additive ℂˣ) 1 :=
  remark_7_32 b ℂˣ ℂ h

theorem unitary_restrict (P : Presented X Circle ℂ) (a : Pi1 X b) :
    lemma_7_36_unitary b h (Quotient.mk (iso X Circle ℂ) P) a =
      P.space.atlas.cocycle.flatMonodromy (F := Circle) P.flat
        (P.space.atlas.cover b).choose (P.space.atlas.cover b).choose_spec (MulOpposite.op a) :=
  DFunLike.congr_fun (regular P.space.atlas.cocycle P.flat ℂ _ _) _

theorem complex_restrict (P : Presented X ℂˣ ℂ) (a : Pi1 X b) :
    lemma_7_36_complex b h (Quotient.mk (iso X ℂˣ ℂ) P) a =
      P.space.atlas.cocycle.flatMonodromy (F := ℂˣ) P.flat
        (P.space.atlas.cover b).choose (P.space.atlas.cover b).choose_spec (MulOpposite.op a) :=
  DFunLike.congr_fun (regular P.space.atlas.cocycle P.flat ℂ _ _) _

end ANNS.CousinData.Flat
