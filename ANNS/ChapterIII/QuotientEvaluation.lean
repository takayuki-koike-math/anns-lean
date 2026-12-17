module

public import ANNS.ChapterIII.CovectorSpace
public import ANNS.ChapterIII.TautologicalFrame
public import ANNS.ChapterIII.DualLocalFrame

/-! # ANNS III.2.26. Evaluation on the line of covectors, including its kernel and image -/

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

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

namespace QuotientLine

open scoped Matrix
set_option maxRecDepth 4096

open Tautological

def evaluation (p : Space n) : H (n+1) →ₗ[ℂ] Module.Dual ℂ (Fiber p) :=
  ((row n).toLinearMap.comp p.submodule.subtype).flip

theorem evaluation_apply (p : Space n) (v : H (n+1)) (a : Fiber p) :
    evaluation p v a = a.val ⬝ᵥ v := rfl

theorem kernel_evaluation (p : Space n) : LinearMap.ker (evaluation p) = kernelSpace p := by
  induction p using Projectivization.ind with
  | h a ha =>
    rw [kernel_mk]
    ext v
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      exact DFunLike.congr_fun h (show Fiber (Projectivization.mk ℂ a ha) from
        ⟨a,mem_line a ha⟩)
    intro h
    apply LinearMap.ext
    rintro ⟨b,hb⟩
    rw [Projectivization.submodule_mk,Submodule.mem_span_singleton] at hb
    obtain ⟨c,rfl⟩ := hb
    change (row n) (c • a) v = 0
    rw [map_smul,LinearMap.smul_apply,h,smul_zero]

theorem eval_generator (p : Space n) (i : Fin (n+1)) (v : H (n+1)) :
    evaluation p v (generator (pivot i) p) =
      (generator (pivot i) p).val ⬝ᵥ v := rfl

theorem onto (p : Space n) : Function.Surjective (evaluation p) := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis n) p
  intro a
  refine ⟨a (generator (pivot i) p) • Pi.single i 1,?_⟩
  apply LinearMap.ext
  intro v
  rw [evaluation_apply,dotProduct_smul,dotProduct_single_one,smul_eq_mul,mul_comm]
  exact (map_smul a (lead (pivot i) v.val) (generator (pivot i) p)).symm.trans
    (congrArg a (expand _ hi v))

def fiberEquiv (p : Space n) :
    (H (n+1) ⧸ kernelSpace p) ≃ₗ[ℂ] Module.Dual ℂ (Fiber p) :=
  (Submodule.quotEquivOfEq _ _ (kernel_evaluation p).symm).trans
    ((evaluation p).quotKerEquivOfSurjective (onto p))

theorem fiberEquiv_mk (p : Space n) (v : H (n+1)) :
    fiberEquiv p ((kernelSpace p).mkQ v) = evaluation p v := rfl

end QuotientLine

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
