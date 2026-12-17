module

public import ANNS.ChapterIII.LineNormData

/-! # ANNS III.2.23. Intrinsic pairing and its expression in any frame -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

namespace Metric

open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} (h h' : L.Metric) (a b c : L.Display)

variable {ι : Type}

namespace NormData

variable (d : NormData L ι)

def globalPair (x : X) : V x →ₗ[ℂ] V x →ₗ⋆[ℂ] ℂ := d.pair (d.cover x).choose x

theorem global_eq (i : ι) (hi : x ∈ (d.chart i).base) (u v : V x) :
    d.globalPair x u v = d.pair i x u v :=
  d.pair_change _ _ (d.cover x).choose_spec hi u v

theorem global_symm (x : X) (u v : V x) :
    d.globalPair x u v = conj (d.globalPair x v u) := by
  obtain ⟨i,hi⟩ := d.cover x
  rw [d.global_eq i hi,d.global_eq i hi,d.pair_eq,d.pair_eq,map_mul,map_mul,
    Complex.conj_ofReal,starRingEnd_self_apply,mul_comm ((d.chart i).frame.read x u 0)]

theorem global_pos (x : X) (v : V x) (hv : v ≠ 0) :
    0 < d.globalPair x v v := by
  obtain ⟨i,hi⟩ := d.cover x
  rw [d.global_eq i hi,d.pair_diag,Complex.zero_lt_real]
  refine mul_pos (pow_pos (norm_pos_iff.mpr ?_) 2) (d.pos i x hi)
  intro h0
  exact hv ((frame_span (d.chart i) hi v).trans (by rw [h0,zero_smul]))

theorem global_frame (i : ι) (hi : x ∈ (d.chart i).base) :
    d.globalPair x (a.basisVector x 0) (a.basisVector x 0) =
      ((‖(d.chart i).coefficient a 0 0 x‖^2 * d.value i x : ℝ) : ℂ) := by
  rw [d.global_eq i hi,d.pair_diag]
  rfl

theorem global_basis (i : ι) (hi : x ∈ (d.chart i).base) :
    d.globalPair x ((d.chart i).basisVector x 0) ((d.chart i).basisVector x 0) =
      (d.value i x : ℂ) := by
  rw [d.global_eq i hi,d.pair_diag,Display.basisVector,
    (d.chart i).frame.read_write ((d.chart i).valid hi)]
  simp

end NormData

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
