module

public import ANNS.ChapterIII.RadialKernel
public import ANNS.ChapterIII.DolbeaultDomainCartan

/-! # ANNS III.2.117. Holomorphic hulls stay inside the same closed Euclidean sub-ball -/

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

namespace Domains
open Coherence
set_option backward.defeqAttrib.useBackward true

open Oka.Stein FubiniStudy
open scoped ComplexConjugate

def ball (n : ℕ) (R : ℝ) : Opens (H n) :=
  ⟨{z | FubiniStudy.sq z < R^2},isOpen_lt FubiniStudy.smooth_sq.continuous continuous_const⟩

def probe (x : H n) : H n →L[ℂ] ℂ :=
  ∑ i, conj (x i) • (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ)

theorem probe_at (x z : H n) : probe x z = ∑ i, z i * conj (x i) := by
  simp [probe,mul_comm]

theorem probe_bound (x z : H n) :
    ‖probe x z‖ ≤ (FubiniStudy.sq z + FubiniStudy.sq x) / 2 := by
  rw [probe_at,FubiniStudy.sq,FubiniStudy.sq,← Finset.sum_add_distrib,Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul,Complex.norm_conj]
  nlinarith [_root_.sq_nonneg (‖z i‖ - ‖x i‖)]

theorem probe_self (x : H n) : ‖probe x x‖ = FubiniStudy.sq x := by
  rw [probe_at,← sq_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (FubiniStudy.sq_nonneg x)]

theorem in_sublevel {Ω : Opens (H n)} {K : Set Ω} {y : Ω} {c : ℝ}
    (hc : ∀ z ∈ K, FubiniStudy.sq z.val ≤ c)
    (hy : y ∈ HolomorphicHull (H n) Ω K) :
    FubiniStudy.sq y.val ≤ c := by
  have h := hy (probe y.val) (probe y.val).contMDiff.contMDiffOn
    ((c + FubiniStudy.sq y.val) / 2) (fun z hz ↦
      (probe_bound _ _).trans (by gcongr; exact hc z hz))
  rw [probe_self] at h
  linarith

theorem hull_closed {Ω : Opens (H n)} (K : Set Ω) :
    IsClosed (HolomorphicHull (H n) Ω K) := by
  rw [← hull_eq]
  exact (manifold (H n) Ω).hull_closed K

end Domains

end ANNS.ChapterIII.ComplexGeometry
