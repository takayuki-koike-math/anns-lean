module

public import ANNSUedaBridge.StabilityDisc
public import ANNSUedaBridge.QuadraticObstruction

/-! # ANNS III.3.11. Positive radius excludes a rational angle by the degree of an iterate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Stability
open Schroeder SmallCycles
variable {α β C c M : ℝ} {q n m j N : ℕ}

open Welding
variable {r s R : ℝ} {h k : ℂ → ℂ} {x y z : ℂ}

open Polynomial

theorem Disc.irrational (a : Disc α r h) : Irrational α := by
  apply (irrational_iff _).mp
  intro n hn e
  let P : ℂ[X] := X^2 + Polynomial.C (rot α) * X
  have v : h '' ball (0:ℂ) r ∈ 𝓝 (h 0) := by
    rw [← a.lin.analytic.hasStrictDerivAt.map_nhds_eq (a.lin.first.trans_ne one_ne_zero)]
    exact image_mem_map (ball_mem_nhds _ a.pos)
  have t : ∀ z ∈ h '' ball (0:ℂ) r, (it P n).eval z = X.eval z := by
    rintro _ ⟨w,hw,rfl⟩
    rw [it_eval,eval_X,show value P = Quadratic.family α from (Quadratic.as_polynomial α).symm,
      a.iterate hw,e,one_mul]
  have m : it P n = X := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact (infinite_of_mem_nhds _ v).mono (fun z hz => t z hz)
  have b := (monomial_normalized (rot α) (le_refl 2)).it_gt hn
  exact b.ne (congrArg Polynomial.natDegree m.symm)

end Stability
end
end ANNS.ChapterIII.Dynamics
