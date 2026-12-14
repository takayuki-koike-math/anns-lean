module

public import ANNS.ChapterI.MonoClasses

/-! # ANNS Lemma I.7.31 — monodromy and suspension are inverse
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

open AlgebraicTopology
variable {X : Type u} [TopologicalSpace X] {G : Type w} [Group G] [TopologicalSpace G]
    {F : Type v} [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F]

variable [LocallyPathConnectedSpace X] [ContinuousSMul G F] {b : X}

def PathAtlas.bundle (T : PathAtlas b X) (ρ : Rep b G) (F : Type v)
    [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F] [FaithfulSMul G F] :
    Presented X G F :=
  ⟨(Datum.mk X (T.suspension ρ)).bundle F,T.flat ρ⟩

theorem PathAtlas.monodromy_bundle (T : PathAtlas b X) (ρ : Rep b G) :
    (T.bundle ρ F).monodromy b = ρ :=
  T.realize ρ F _ (T.cover b).choose_spec

variable [IsTopologicalGroup G] [PathConnectedSpace X]

def suspension (T : PathAtlas b X) : RepClasses b G → Classes X G F :=
  Quotient.map (fun ρ ↦ T.bundle ρ F) (by
    intro ρ σ h
    apply ((T.bundle ρ F).iso_iff (T.bundle σ F) b).mpr
    rw [T.monodromy_bundle,T.monodromy_bundle]
    exact h)

theorem right_inverse (T : PathAtlas b X) :
    RightInverse (suspension (G := G) (F := F) T) (representation b) := by
  intro ρ
  refine Quotient.inductionOn ρ ?_
  intro r
  exact congrArg (Quotient.mk (conjugacy b G)) (T.monodromy_bundle (F := F) r)

/-- The inverse is independent of the chosen local path frames. -/
theorem suspension_independent (S T : PathAtlas b X) :
    suspension (G := G) (F := F) S = suspension T := by
  funext r
  apply injective b
  exact (right_inverse S r).trans (right_inverse T r).symm

def classification (T : PathAtlas b X) : Classes X G F ≃ RepClasses b G where
  toFun := representation b
  invFun := suspension T
  right_inv := right_inverse T
  left_inv a := injective b (right_inverse T (representation b a))

/-- Theorem for the actual ANNS flat-equivalence relation on bundles.
Any faithful action works, in particular a free transitive action. -/
def lemma_7_31 (b : X) (h : SimpleNeighborhoods X) :
    Classes X G F ≃ RepClasses b G :=
  classification (localPaths b h)

theorem lemma_7_31_apply (b : X) (h : SimpleNeighborhoods X) (P : Presented X G F) :
    lemma_7_31 b h (Quotient.mk (iso X G F) P) =
      Quotient.mk (conjugacy b G) (P.monodromy b) := rfl

end ANNS.CousinData.Flat
