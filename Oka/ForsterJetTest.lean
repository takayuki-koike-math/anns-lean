module

public import Oka.ForsterJetVector
public import Oka.ForsterDualSpan

/-! A simultaneous test on the first jets of local coefficient rows, parameterized by the projective dual. -/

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
variable (C : FrameCover M n d) (i : C.T) (r : Fin (C.F i).length)

def jetTest : Stein.Test C.Parameters ((C.F i).E × DualChart r)
    (((C.F i).D : Set (C.F i).E) ×ˢ (univ : Set (DualChart r))) where
  eval a z := ∑ k, normalized r z.2 k * (C.F i).jet (a.val i) z.1 k
  cont a z hz := by
    apply tendsto_finsetSum
    intro k _
    let j := (C.F i).index k
    let h := ((C.entry i j.1).comp
      (continuous_fst (Y := (C.F i).E × DualChart r))).prodMk
      (continuous_fst.comp continuous_snd)
    have e := (First.cont j.2 (a.val i j.1) hz.1).comp (x := (a,z)) h.continuousAt
    exact (((normalized_cont r k).comp (continuous_snd.comp continuous_snd)).continuousAt.mul e)
  diff a z hz := by
    apply DifferentiableAt.fun_sum
    intro k _
    let j := (C.F i).index k
    exact (((normalized_diff r k).differentiableAt).comp _ differentiableAt_snd).mul
      ((First.diff j.2 (a.val i j.1) hz.1).comp _ differentiableAt_fst)
  perturb a b c z hz := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change normalized r z.2 k * (C.F i).jet (a.val i + c • b.val i) z.1 k = _
    rw [(C.F i).jet_perturb _ _ c hz.1,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem jet_bound :
    Module.finrank ℝ ((C.F i).E × DualChart r) <
      2 * Fintype.card (Fin (n * (d + 1) + d)) := by
  have t := Fintype.card_subtype_lt (p := fun k => k ≠ r) (x := r) (not_not.mpr rfl)
  rw [Fintype.card_fin] at t
  rw [Module.finrank_prod,complex_card,complex_card,Fintype.card_fin]
  have k := C.bound i
  have l : (C.F i).length ≤ n * (d+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ k)
  omega

end FrameCover
end Oka.Grauert.Forster
