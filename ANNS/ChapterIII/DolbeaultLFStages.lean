module

public import ANNS.ChapterIII.DolbeaultLFSpace
public import ANNS.ChapterI.StrictLFComplete

/-! # ANNS III.2.115. The stages exhaust the compactly supported space and embed as closed subspaces -/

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

variable (K : CompactExhaustion X)

theorem lf_continuous_iff
    {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℂ W] [IsScalarTower ℝ ℂ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] [LocallyConvexSpace ℝ W]
    (f : C.LF p q K →ₗ[ℂ] W) :
    Continuous f ↔ ∀ j,Continuous (f ∘ C.insertStage p q K j) :=
  LocallyConvexFinal.continuous_iff _ (f.restrictScalars ℝ)

theorem lf_smul_const (a : ℂ) : Continuous (fun v : C.LF p q K ↦ a • v) := by
  apply (C.lf_continuous_iff p q K (W := C.LF p q K)
    (LinearMap.lsmul ℂ (C.LF p q K) a)).mpr
  exact fun j ↦ (C.insertStage p q K j).continuous.comp (continuous_const_smul a)

instance : ContinuousSMul ℂ (C.LF p q K) := by
  constructor
  have h := ((Complex.continuous_re.comp continuous_fst).smul
    (continuous_snd : Continuous (Prod.snd : ℂ × C.LF p q K → C.LF p q K))).add
      ((Complex.continuous_im.comp continuous_fst).smul
        ((C.lf_smul_const p q K Complex.I).comp continuous_snd))
  apply h.congr
  intro z
  change (z.1.re : ℂ) • z.2 + (z.1.im : ℂ) • (Complex.I • z.2) = z.1 • z.2
  rw [smul_smul,← add_smul]
  exact congrArg (· • z.2) (Complex.re_add_im _)

theorem stage_embedding (j : ℕ) : IsUniformEmbedding (C.insertStage p q K j) :=
  IsUniformEmbedding.of_comp (f := C.insertStage p q K j) (g := C.into p q K)
    (C.insertStage p q K j).uniformContinuous (C.into p q K).uniformContinuous
    isUniformEmbedding_subtypeVal

theorem stage_closed (j : ℕ) : IsClosedEmbedding (C.insertStage p q K j) :=
  (C.stage_embedding p q K j).isClosedEmbedding

def step (j : ℕ) : Submodule ℝ (C.LF p q K) where
  carrier := {v | v.val ∈ C.Stage p q K j}
  zero_mem' := (C.Stage p q K j).zero_mem
  add_mem' := (C.Stage p q K j).add_mem
  smul_mem' z _ h := (C.Stage p q K j).smul_mem (z : ℂ) h

theorem step_mono : Monotone (C.step p q K) :=
  fun _ _ h _ hv ↦ C.fixed_mono p q _ _ (K.subset h) hv

theorem step_cover (v : C.LF p q K) : ∃ j, v ∈ C.step p q K j := by
  obtain ⟨L,hL⟩ := v.property
  obtain ⟨j,hj⟩ := K.exists_superset_of_isCompact L.isCompact
  exact ⟨j,C.fixed_mono p q _ _ hj hL⟩

end Cover

end FormTopology

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
