module

public import Oka.SmoothLocusAlgebra
public import Oka.AnalyticSpaceMinimalEmbedding
public import Oka.RelativeFlatnessReducedPatch
public import Oka.LocalDimensionAmbient

/-! The local dimension, embedding dimension and regularity of an analytic local ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SmoothLocus
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {x : X} {y : Y} {m : ℕ}

theorem dimension (x : X) :
    localDim X.A univ x = ringKrullDim (X.LocalRing x) :=
  LocalDimension.ambient X.T X.atlas x

theorem bound (x : X) : localDim X.A univ x ≤ embeddingDimension x := by
  rw [dimension]
  exact ringKrullDim_le_spanFinrank_maximalIdeal _

theorem regular_iff (x : X) :
    IsRegularLocalRing (X.LocalRing x) ↔
      localDim X.A univ x = embeddingDimension x := by
  rw [dimension, isRegularLocalRing_iff]
  exact eq_comm

theorem parameters_of_reg (r : IsReduced (X.LocalRing x)) (h : x ∈ reg X.A) :
    ∃ n, Depth.HasParameters (X.LocalRing x) n := by
  obtain ⟨U,u,_,n,⟨t⟩⟩ := patch_inside h (show x ∈ (⊤ : Opens X) from trivial)
  let j := OpenPart.inclusion U
  let p : OpenPart.space U := ⟨x,u⟩
  let e := RingEquiv.ofBijective (j.stalkMap p) ((OpenPart.immersion U).stalk p)
  let _ : IsReduced (X.LocalRing (j.base p)) := r
  have b : IsReduced ((OpenPart.space U).LocalRing p) := isReduced_of_injective e.symm e.symm.injective
  exact ⟨_, RelativeFlatness.move_parameters e.symm
    (RelativeFlatness.patch_parameters (X := OpenPart.space U) (x := p) b t)⟩

theorem regular_of_reg (r : IsReduced (X.LocalRing x)) (h : x ∈ reg X.A) :
    IsRegularLocalRing (X.LocalRing x) :=
  regular_of_parameters (parameters_of_reg r h).choose_spec

theorem regular_equiv (e : X.LocalRing x ≃+* Y.LocalRing y) :
    IsRegularLocalRing (X.LocalRing x) ↔ IsRegularLocalRing (Y.LocalRing y) :=
  ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩
end Oka.Grauert.AnalyticSpace.SmoothLocus
