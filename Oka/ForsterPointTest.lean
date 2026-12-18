module

public import Oka.ForsterCoordinates

/-! The determinant of two lifted scalar rows, using a fixed lift of the unit as denominator. -/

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
open First
variable (C : FrameCover (unit X) 1 d) (u : C.Parameters) (i j : C.T)

def pointTest : Stein.Test C.Parameters ((C.F i).E × (C.F j).E)
    (((C.F i).D : Set (C.F i).E) ×ˢ ((C.F j).D : Set (C.F j).E)) where
  eval a z := (a.val i 0).function z.1 * (u.val j 0).function z.2 -
    (a.val j 0).function z.2 * (u.val i 0).function z.1
  cont a z hz := by
    let h := ((C.entry i 0).comp (continuous_fst (Y := (C.F i).E × (C.F j).E))).prodMk
      (continuous_fst.comp continuous_snd)
    let g := ((C.entry j 0).comp (continuous_fst (Y := (C.F i).E × (C.F j).E))).prodMk
      (continuous_snd.comp continuous_snd)
    have hi := ((a.val i 0).at_point hz.1).comp (x := (a,z)) h.continuousAt
    have hj := ((a.val j 0).at_point hz.2).comp (x := (a,z)) g.continuousAt
    exact (hi.mul (((u.val j 0).analytic _ hz.2).continuousAt.comp (x := (a,z)) (f := Prod.snd ∘ Prod.snd)
      (continuous_snd.comp continuous_snd).continuousAt)).sub
      (hj.mul (((u.val i 0).analytic _ hz.1).continuousAt.comp (x := (a,z)) (f := Prod.fst ∘ Prod.snd)
      (continuous_fst.comp continuous_snd).continuousAt))
  diff a z hz :=
    ((((a.val i 0).analytic _ hz.1).differentiableAt.comp _ differentiableAt_fst).mul
      (((u.val j 0).analytic _ hz.2).differentiableAt.comp _ differentiableAt_snd)).sub
      ((((a.val j 0).analytic _ hz.2).differentiableAt.comp _ differentiableAt_snd).mul
      (((u.val i 0).analytic _ hz.1).differentiableAt.comp _ differentiableAt_fst))
  perturb a b c z hz := by
    change ((a.val i 0 + c • b.val i 0).function z.1 * _ -
      (a.val j 0 + c • b.val j 0).function z.2 * _) = _
    rw [BoundedHolomorphic.perturb _ _ c hz.1,BoundedHolomorphic.perturb _ _ c hz.2]
    ring

end FrameCover
end Oka.Grauert.Forster
