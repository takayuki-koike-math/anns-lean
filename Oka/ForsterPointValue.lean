module

public import Oka.ForsterCoordinates

/-! The value of a global function is its local coefficient times the chosen frame's value. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace Frame
open First _root_.Oka.Grauert.Nullstellensatz StalkRing
variable (F : Forster.Frame (unit X) 1)

theorem point_value (h : x ∈ F.U) (a : F.Row) (s : Coeff X.R ⊤)
    (e : F.value h a = atGerm (M := unit X) s x) :
    X.A.val (X.T.map ⊤ s) x =
      (a 0).function (F.center h).val * X.A.val (X.T.map ⊤ (F.s 0)) x := by
  let _ := StalkModule.structureAt X.scalars (unit X) x
  have l := (unitEquiv_global X.scalars x s).trans (e.symm.trans (F.formula h a))
  rw [combine,Fintype.linearCombination_apply,Fin.sum_univ_one] at l
  have k : global X.R x s = F.matrix h a 0 * global X.R x (F.s 0) := by
    apply (unitEquiv X.scalars x).injective
    change _ = unitEquiv X.scalars x (F.matrix h a 0 • global X.R x (F.s 0))
    rw [map_smul,unitEquiv_global X.scalars x (F.s 0)]
    exact l
  have q := congrArg (X.residue x) k
  rw [map_mul,F.residue_matrix] at q
  exact (eval_germ X.T (show x ∈ (⊤ : Opens X) from trivial) s).symm.trans
    (q.trans (congrArg ((a 0).function (F.center h).val * ·)
      (eval_germ X.T (show x ∈ (⊤ : Opens X) from trivial) (F.s 0))))

end Frame
end Oka.Grauert.Forster
