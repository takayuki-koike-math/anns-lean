module

public import Oka.CutSliceIdeal

/-! Exactness with estimates for regular functions on Stein opens of bounded embedding dimension. The ambient ideal may have infinitely many global generators. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Montel
variable {X : Type} [TopologicalSpace X] {A : Functions X} {M : SheafOfModules.{0} A.R}
variable {U W L : Opens X} {I : Type} [Fintype I]
open scoped Charts Entire Tube
open Charts
variable {k : L ≤ U} {s : Coeff A.R U}
namespace Slice
variable (R : Slice s k)
 [Context A]


theorem correction (z : ℕ → R.Z) (hz : R.H.zero z) (he : ∀ i, R.small.map (z i) = 0) :
    ∃ b, R.G.rapid b ∧ Eval R.H R.axis b z ∧ ∀ p, R.D.trace.map (b p) = 0 := by
  have hq : let _ := R.H.metric; IsClosed (R.small.map.ker : Set R.Z) := by
    let _ := R.H.metric
    exact isClosed_eq (show Continuous R.small.map from R.small.cont R.D.smooth) continuous_const
  obtain ⟨a,ha,hi,e⟩ := R.T.lift_ideals R.H R.ideal R.small.map.ker R.ideal_closed hq
    R.restrict.map (R.restrict.cont (Tube.smooth _)) R.ideal_maps R.ideal_onto hz he
  refine ⟨_,Tube.rapid ha,(funext e) ▸ (R.power ha),?_⟩
  intro p
  apply A.ext
  intro u
  rw [map_zero,R.D.trace.ev]
  apply Tube.vanish p (R.D.j u)
  intro w hw
  rw [Tube.ev _ _ _ hw]
  exact hi _ u w hw

include R in
theorem exactness :
    Graph (scalars A U) (scalars A L) (coeffAxis s k) ∧
      Total (scalars A U) (scalars A L) (coeffAxis s k) := by
  have ar : Arrow R.G (scalars A U) R.axis (coeffAxis s k) R.D.trace.map :=
    ⟨R.D.trace.cont R.D.smooth,R.D.trace.linear R.D.smooth,R.compatible.coord⟩
  exact graph_correct ar R.compatible (R.small.cont R.D.smooth) R.D.onto
    (hol_total R.D.smooth R.openCut) (fun _ => hol_kernel R.D.smooth R.openCut)
    (fun _ => hol_vanishes R.D.smooth R.openCut)
    (fun _ => hol_growth R.D.smooth _ _) (fun _ => hol_injective)
    R.series_onto R.correction

end Slice

end Oka.Grauert.Cut
