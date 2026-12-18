module

public import Oka.GlobalZerosCurve
public import Oka.CurveDomains
public import Oka.SteinCriterion

/-! The nonnegative integers as a closed discrete subset of the complex line. Prescribe arbitrary orders there. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
open LineSupport
local instance : LocallyCompactSpace Line := isClosed_univ.locallyCompactSpace

def integer (n : ℕ) : Line := ⟨n,trivial⟩

theorem integer_injective : Function.Injective integer := by
  intro m n h
  exact Nat.cast_injective (R := ℂ) (congrArg Subtype.val h)

theorem integers : Remmert.Isolated (Set.range integer) := by
  intro p
  obtain ⟨k,hk⟩ := exists_nat_gt ‖p.val‖
  have e : ∀ᶠ z : Line in 𝓝 p, ‖z.val‖ < k :=
    ((continuous_subtypeVal.norm).continuousAt).eventually (gt_mem_nhds hk)
  filter_upwards [e,finite_isolated ((Set.finite_Iio k).image integer) p] with y h l
  rintro ⟨n,rfl⟩
  apply l
  change ‖(n : ℂ)‖ < k at h
  rw [Complex.norm_natCast] at h
  exact ⟨n,show n < k by exact_mod_cast h,rfl⟩

theorem plane_stein : IsStein LineSupport.A :=
  LineSupport.presentation.closed_stein isClosed_univ.isClosedEmbedding_subtypeVal

theorem orders (m : ℕ → ℕ) :
    ∃ f : LineSupport.A.Global, ∀ n : ℕ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g ↑n ∧ g ↑n = 1 ∧
      ∀ᶠ z in 𝓝 (integer n), LineSupport.A.val f z = (z.val - n) ^ m n * g z.val := by
  let e := Equiv.ofInjective integer integer_injective
  obtain ⟨f,hf⟩ := prescribe Curve.plane plane_stein integers (fun y => m (e.symm y))
  refine ⟨f,fun n => ?_⟩
  obtain ⟨u,hu,h⟩ := hf (e n)
  rw [e.symm_apply_apply] at h
  exact written Curve.plane (integer n) _ f u hu h
end Oka.Grauert.GlobalZeros
