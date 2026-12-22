module

public import ANNS.ChapterIII.BundleFormCurrentMap
public import ANNS.ChapterIII.PoincareOneOne
public import ANNS.ChapterIII.RealDeRham

/-! # ANNS III.2.139–140. The exterior complex of scalar currents in total degree -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurrentDR

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

abbrev LocalCurrent (Ω : Opens (H n)) := Bidegree.Field (Current Ω) n

def total (Ω : Opens (H n)) (k : ℕ) : Submodule ℂ (LocalCurrent Ω) :=
  Submodule.span ℂ {v | ∃ p q : ℕ,p+q = k ∧ v ∈ forms (Current Ω) n p q}

theorem homogeneous {v : LocalCurrent Ω} (h : v ∈ forms (Current Ω) n p q)
    (e : p+q=k) : v ∈ total Ω k :=
  Submodule.subset_span ⟨p,q,e,h⟩

theorem scalar (v : Current Ω) : v ⊗ₜ[ℂ] 1 ∈ forms (Current Ω) n 0 0 := by
  simpa only [word_zero,one_mul] using
    pure_mem v (0 : Fin 0 → H n) (0 : Fin 0 → H n)

theorem diff {v : LocalCurrent Ω} (hv : v ∈ total Ω k) :
    d (currentDirection Ω) v ∈ total Ω (k+1) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    exact Submodule.add_mem _ (homogeneous (hol_shift _ h) (by omega))
      (homogeneous (anti_shift _ h) (by omega))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem conjugate_diff (v : Current Ω) :
    dc (currentDirection Ω) (v ⊗ₜ[ℂ] 1) ∈ total Ω 1 := by
  let w := v ⊗ₜ[ℂ] (1 : Alg n)
  change dcScale • (onCurrents Ω .hol w - onCurrents Ω .anti w) ∈ _
  apply Submodule.smul_mem
  rw [sub_eq_add_neg,← neg_one_smul ℂ (onCurrents Ω .anti w)]
  apply Submodule.add_mem
  · exact homogeneous (hol_shift _ (scalar v)) rfl
  exact Submodule.smul_mem _ (-1:ℂ) (homogeneous (anti_shift _ (scalar v)) rfl)

theorem diff_square (v : LocalCurrent Ω) :
    d (currentDirection Ω) (d (currentDirection Ω) v) = 0 := by
  change onCurrents Ω .hol (onCurrents Ω .hol v + onCurrents Ω .anti v) +
    onCurrents Ω .anti (onCurrents Ω .hol v + onCurrents Ω .anti v) = _
  rw [map_add,map_add,(mini_exercise_1_10 Ω .hol).2.2,(mini_exercise_1_10 Ω .anti).2.2,
    zero_add,add_zero,mixed_currents]

theorem smooth {v : Local Ω} (hv : v ∈ totalDegree Ω k) :
    asCurrent Ω v ∈ total Ω k := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    exact homogeneous (asCurrent_type h) e
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end ANNS.ChapterIII.ComplexGeometry.CurrentDR