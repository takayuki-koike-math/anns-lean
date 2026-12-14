module

public import ANNS.ChapterI.GreeneDirections
public import ANNS.ChapterI.GreeneBounds
public import ANNS.ChapterI.FrechetClosedGraph
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Closed scalar function spaces with the compact-open topology
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open Module

variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}

def ev (H : Submodule ℝ C(M,ℝ)) (x : M) : H →ₗ[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ x).toLinearMap.comp H.subtype

theorem ev_apply (x : M) (f : H) : ev H x f = f.val x := rfl

theorem ev_continuous (H : Submodule ℝ C(M,ℝ)) (x : M) : Continuous (ev H x) :=
  (ContinuousMap.evalCLM ℝ x).continuous.comp continuous_subtypeVal

variable [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]

omit [T2Space M] [SecondCountableTopology M] in
theorem ev_joint (H : Submodule ℝ C(M,ℝ)) :
    Continuous (fun p : M × H ↦ ev H p.1 p.2) :=
  (continuous_subtypeVal.comp continuous_snd).eval continuous_fst

omit [T2Space M] in
theorem compact_tests (H : Submodule ℝ C(M,ℝ)) :
    ∃ S : Set H,IsCompact S ∧ (0 : H) ∈ S ∧ Detects S := by
  let : SecondCountableTopology H :=
    Topology.IsInducing.secondCountableTopology (f := H.subtype) .subtypeVal
  exact compact_directions

omit [T2Space M] in
theorem box_baire (hH : IsClosed (H : Set C(M,ℝ))) (S : Set H) :
    BaireSpace (Box (ev H) S k) := by
  let : IsCompletelyMetrizableSpace H := hH.isCompletelyMetrizableSpace
  let : IsCompletelyMetrizableSpace (Box (ev H) S k) :=
    (closed_box _ S (ev_continuous H)).isCompletelyMetrizableSpace
  infer_instance

end ANNS.GreeneWu
