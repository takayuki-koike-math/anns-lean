module

public import ANNS.ChapterI.MonoRealize

/-! # Flat isomorphism classes and conjugacy classes of representations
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

omit [TopologicalSpace G] in
theorem conj_equivalence {b : X} : Equivalence (Conjugate (x := b) (G := G)) where
  refl ρ := ⟨1,by simp⟩
  symm := by
    rintro ρ σ ⟨g,hg⟩
    refine ⟨g⁻¹,fun a ↦ ?_⟩
    rw [hg]
    group
  trans := by
    rintro ρ σ τ ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨h*g,fun a ↦ ?_⟩
    rw [hh,hg]
    group

def conjugacy (b : X) (G : Type w) [Group G] : Setoid (Rep b G) :=
  ⟨Conjugate,conj_equivalence⟩

abbrev RepClasses (b : X) (G : Type w) [Group G] := Quotient (conjugacy b G)

variable (X G F) in
structure Presented where
  space : Presentation X G F
  flat : space.atlas.cocycle.IsFlat

namespace Presented

variable (P Q : Presented X G F) (b : X)

def monodromy : Rep b G :=
  P.space.atlas.cocycle.flatMonodromy (F := F) P.flat
    (P.space.atlas.cover b).choose (P.space.atlas.cover b).choose_spec

variable [ContinuousSMul G F]

def Isomorphic : Prop := P.space.atlas.FlatIsomorphic Q.space.atlas P.flat Q.flat

variable [IsTopologicalGroup G] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

theorem iso_iff : P.Isomorphic Q ↔ Conjugate (P.monodromy b) (Q.monodromy b) :=
  P.space.atlas.lemma_7_31_iff Q.space.atlas _ _ _ _
    (P.space.atlas.cover b).choose_spec (Q.space.atlas.cover b).choose_spec

theorem equivalence : Equivalence (fun P Q : Presented X G F ↦ P.Isomorphic Q) := by
  let b : X := Classical.arbitrary X
  exact ⟨fun P ↦ (P.iso_iff P b).mpr (conj_equivalence.refl _),
    fun {P Q} h ↦ (Q.iso_iff P b).mpr (conj_equivalence.symm ((P.iso_iff Q b).mp h)),
    fun {P Q R} h k ↦ (P.iso_iff R b).mpr
      (conj_equivalence.trans ((P.iso_iff Q b).mp h) ((Q.iso_iff R b).mp k))⟩

end Presented

variable (X G F) [ContinuousSMul G F] [IsTopologicalGroup G]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]

def iso : Setoid (Presented X G F) := ⟨fun P Q ↦ P.Isomorphic Q,Presented.equivalence⟩
abbrev Classes := Quotient (iso X G F)

variable {X G F}
def representation (b : X) : Classes X G F → RepClasses b G :=
  Quotient.map (fun P ↦ P.monodromy b) (fun P Q ↦ (P.iso_iff Q b).mp)

theorem injective (b : X) : Injective (representation (G := G) (F := F) b) := by
  intro P Q
  refine Quotient.inductionOn₂ P Q ?_
  intro P Q h
  exact Quotient.sound ((P.iso_iff Q b).mpr (Quotient.exact h))

end ANNS.CousinData.Flat
