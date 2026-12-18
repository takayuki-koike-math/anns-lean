module

public import Oka.ForsterCovectors

/-! The test of a lifted coefficient row against a normalized covector is holomorphic in both variables. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
variable (C : FrameCover M n d) (i : C.T) (r : Fin n)

def test : Stein.Test C.Parameters ((C.F i).E × DualChart r)
    (((C.F i).D : Set (C.F i).E) ×ˢ (univ : Set (DualChart r))) where
  eval a z := ∑ j, normalized r z.2 j * (a.val i j).function z.1
  cont a z hz := by
    apply tendsto_finsetSum
    intro j _
    let h := ((C.entry i j).comp
      (continuous_fst (Y := (C.F i).E × DualChart r))).prodMk
      (continuous_fst.comp continuous_snd)
    have e := ((a.val i j).at_point hz.1).comp (x := (a,z)) h.continuousAt
    exact (((normalized_cont r j).comp (continuous_snd.comp continuous_snd)).continuousAt.mul e)
  diff a z hz := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (((normalized_diff r j).differentiableAt).comp _ differentiableAt_snd).mul
      (((a.val i j).analytic _ hz.1).differentiableAt.comp _ differentiableAt_fst)
  perturb a b c z hz := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change normalized r z.2 j * (a.val i j + c • b.val i j).function z.1 = _
    rw [BoundedHolomorphic.perturb _ _ _ hz.1]
    ring

theorem detectable (z : (C.F i).E) (hz : z ∈ (C.F i).D) (v : DualChart r) :
    ∃ a, (C.test i r).eval a (z,v) ≠ 0 := by
  obtain ⟨a,ha⟩ := C.standard i r
  refine ⟨a,?_⟩
  change (∑ j, normalized r v j * (C.F i).vector (a.val i) z j) ≠ 0
  rw [ha,(C.F i).basis_vector _ hz,Finset.sum_eq_single r]
  · simp [normalized]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp
end FrameCover
end Oka.Grauert.Forster
