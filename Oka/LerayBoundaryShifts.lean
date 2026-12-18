module

public import Oka.LerayBoundaryVertical
public import Oka.LerayBoundarySigns

/-! The iterated Ext convention differs from the cochain connecting morphism by one sign at each preceding syzygy. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)

theorem through (j n k : ℕ) (h : n+1+j = k) (x : (under (syz J j)).H (n+1)) :
    iterated I (j+1) n (k+1) (by omega)
      (Sheaf.H.map (mapAb (lift T j)) (n+1) x) =
    sign (j+1) (vert e k (iterated J j n k h x)) := by
  induction j generalizing n with
  | zero =>
    subst k
    exact initial e T _ x
  | succ j ih =>
    have h' : n+1+1+j = k := by omega
    change iterated I (j+1) (n+1) (k+1) (by omega)
      (Serre.δ I (j+1) (n+1) (Sheaf.H.map (mapAb (lift T (j+1))) (n+1) x)) =
      -sign (j+1) (vert e k (iterated J j (n+1) k h' (Serre.δ J j (n+1) x)))
    rw [cross,map_neg,ih]

theorem compute_lift (q : ℕ) (x : Sec (syz J q) ⊤) :
    compute I (q+1) (action (lift T q) ⊤ x) =
      sign (q+1) (vert e q (compute J q x)) := by
  have z : hzero _ (action (lift T q) ⊤ x) =
      Sheaf.H.map (mapAb (lift T q)) 0 (hzero _ x) :=
    (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) (mapAb (lift T q)) x).symm
  change iterated I q 0 (q+1) (by omega) (Serre.δ I q 0 (hzero _ (action (lift T q) ⊤ x))) = _
  rw [z]
  cases q with
  | zero => exact initial e T 0 (hzero _ x)
  | succ j =>
    rw [cross,map_neg,through e]
    rfl
end Oka.Grauert.LerayBoundary
