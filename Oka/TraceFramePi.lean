module

public import Oka.FrameDomainTopInterpolation
public import Oka.StalkQuotient

/-! Reduction of a finite list of coordinates, including the empty list. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFrame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {K I H L : Type} [CommRing K] [Fintype I]
variable [AddCommGroup H] [Module K H] [AddCommGroup L] [Module K L]
variable (J : Ideal K)

def modIdeal (I : Type) : (I → K) →ₗ[K] (I → K ⧸ J) :=
  LinearMap.pi fun i => (Ideal.Quotient.mkₐ K J).toLinearMap.comp (LinearMap.proj i)

omit [Fintype I] in
theorem onto : Function.Surjective (modIdeal J I) := by
  intro z
  choose y hy using fun i => Ideal.Quotient.mk_surjective (z i)
  exact ⟨y,funext hy⟩

theorem kernel (z : I → K) :
    modIdeal J I z = 0 ↔ z ∈ J • (⊤ : Submodule K (I → K)) := by
  constructor
  · intro h
    have e : z = ∑ i, z i • Pi.single i (1 : K) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,apply_ite]
    rw [e]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h i)) Submodule.mem_top
  intro h
  exact (show J • (⊤ : Submodule K (I → K)) ≤ LinearMap.ker (modIdeal J I) from by
    apply Submodule.smul_le.mpr
    intro a ha y _
    apply LinearMap.mem_ker.mpr
    funext i
    change Ideal.Quotient.mk J (a * y i) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ ha)) h
end Oka.Grauert.TraceFrame
