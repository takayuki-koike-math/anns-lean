module

public import Oka.SyzygyShift

/-! A fixed cohomology class map on global syzygy sections, with its kernel and scalar action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Canonical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Serre Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable (a : M ⟶ N) (I : InjectiveResolution M) (J : InjectiveResolution N)


def compute : ∀ j : ℕ, Sec (syz I j) ⊤ →+ (under M).H j
  | 0 => (hzero M).toAddMonoidHom
  | j+1 =>
    (iterated I j 0 (j+1) (by omega)).toAddMonoidHom.comp
      ((Serre.δ I j 0).comp (hzero (syz I (j+1))).toAddMonoidHom)

theorem compute_onto (q : ℕ) : Function.Surjective (compute I q) := by
  cases q with
  | zero => exact (hzero M).surjective
  | succ j =>
    exact (iterated I j 0 (j+1) (by omega)).surjective.comp
      ((delta_onto I j 0).comp (hzero _).surjective)

theorem compute_zero (q : ℕ) (x : Sec (syz I q) ⊤) :
    compute I q x = 0 ↔ Cech.Boundary I q x := by
  cases q with
  | zero => exact (hzero M).map_eq_zero_iff
  | succ j =>
    change iterated I j 0 (j+1) (by omega) (Serre.δ I j 0 (hzero _ x)) = 0 ↔ _
    rw [(iterated I j 0 (j+1) (by omega)).map_eq_zero_iff,delta_zero]

theorem compute_smul (q : ℕ) (s : Coeff R ⊤) (x : Sec (syz I q) ⊤) :
    compute I q (s • x) = Sheaf.H.map (Serre.mult M s) q (compute I q x) := by
  cases q with
  | zero => exact hzero_smul s x
  | succ j =>
    let e := iterated I j 0 (j+1) (by omega)
    change e (Serre.δ I j 0 (hzero _ (s • x))) = _
    rw [hzero_smul]
    exact (congrArg e (delta_smul s (row_exact I j) 0 (hzero _ x))).trans
      (iterated_smul I j 0 (j+1) (by omega) s _)

theorem zero_natural (x : Sec M ⊤) :
    hzero N (action a ⊤ x) = Sheaf.H.map (mapAb a) 0 (hzero M x) :=
  (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens X)) (mapAb a) x).symm

theorem compute_natural (q : ℕ) (x : Sec (syz I q) ⊤) :
    compute J q (action (syzMap a I J q) ⊤ x) = Sheaf.H.map (mapAb a) q (compute I q x) := by
  cases q with
  | zero => exact zero_natural a x
  | succ j =>
    change iterated J j 0 (j+1) (by omega)
      (Serre.δ J j 0 (hzero _ (action (syzMap a I J (j+1)) ⊤ x))) = _
    rw [zero_natural,delta_natural]
    exact iterated_natural a I J j 0 (j+1) (by omega) _

end Oka.Grauert.Canonical
