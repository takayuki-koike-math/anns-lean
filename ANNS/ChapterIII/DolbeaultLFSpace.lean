module

public import ANNS.ChapterIII.DolbeaultFixedSupport
public import ANNS.ChapterI.LocallyConvexFinal

/-! # ANNS III.2.115. The locally convex direct limit on compactly supported forms -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}


open ANNS.SmoothFunctions
variable {P}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4096

namespace FormTopology
open Positivity Set.powersetCard Topology

namespace Cover
variable (C : Cover P) (p q : ℕ)

open ANNS.LocallyConvexFinal ANNS
variable [T2Space X]

def compact : Submodule ℂ (C.Global p q) where
  carrier := {v | ∃ L : Compacts X, v ∈ C.fixed p q L}
  zero_mem' := ⟨⊥,Submodule.zero_mem _⟩
  add_mem' := by
    rintro _ _ ⟨L,hL⟩ ⟨M,hM⟩
    exact ⟨L ⊔ M,Submodule.add_mem _ (C.fixed_mono p q L _ subset_union_left hL)
      (C.fixed_mono p q M _ subset_union_right hM)⟩
  smul_mem' a _ hv := by
    obtain ⟨L,hL⟩ := hv
    exact ⟨L,Submodule.smul_mem _ a hL⟩

instance : AddCommGroup (C.compact p q) := (C.compact p q).addCommGroup

variable (K : CompactExhaustion X)

def stageSet (j : ℕ) : Compacts X := ⟨K j,K.isCompact j⟩

abbrev Stage (j : ℕ) := C.fixed p q (stageSet K j)

def stageMap (j : ℕ) : C.Stage p q K j →ₗ[ℂ] C.compact p q :=
  Submodule.inclusion (fun _ hv ↦ ⟨stageSet K j,hv⟩)

abbrev realStage (j : ℕ) := (C.stageMap p q K j).restrictScalars ℝ

abbrev LF := LocallyConvexFinal.Space (V := C.compact p q)
  (F := fun j : ℕ ↦ C.Stage p q K j) (C.realStage p q K)

def insertStage (j : ℕ) : C.Stage p q K j →L[ℂ] C.LF p q K where
  toLinearMap := C.stageMap p q K j
  cont := (LocallyConvexFinal.inclusion (C.realStage p q K) j).continuous

def into : C.LF p q K →L[ℂ] C.Global p q where
  toLinearMap := (C.compact p q).subtype
  cont := by
    apply (LocallyConvexFinal.continuous_iff (C.realStage p q K)
      (show C.LF p q K →ₗ[ℝ] C.Global p q from
        {toFun := Subtype.val,map_add' := fun _ _ ↦ rfl,map_smul' := fun _ _ ↦ rfl})).mpr
    exact fun j ↦ (C.Stage p q K j).subtypeL.continuous

instance : T2Space (C.LF p q K) :=
  T2Space.of_injective_continuous (f := C.into p q K)
    Subtype.val_injective (C.into p q K).continuous

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
