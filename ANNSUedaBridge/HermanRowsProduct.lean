module

public import ANNSUedaBridge.HermanRowsJet

/-! # ANNS III.3.11. Product estimates on a bounded window. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A H M N r u v y x : ℝ} {z w a b c d : ℂ}
  {F G J U : ℂ → ℂ} {f g h : ℝ → ℂ}
def dprod (f g p q : ℝ → ℂ) (x : ℝ) := g x * p x + f x * q x

theorem InnerJet.nonneg (j : InnerJet N f g h) : 0 ≤ N :=
  (norm_nonneg _).trans (j.size 0 (by norm_num))

theorem InnerJet.multiply {p q t : ℝ → ℂ} (a : InnerJet M f g h) (b : InnerJet N p q t) :
    InnerJet (4*M*N) (f*p) (dprod f g p q) (dprod g h p q + dprod f g q t) := by
  have prod (w z : ℂ) (hw : ‖w‖ ≤ M) (hz : ‖z‖ ≤ N) : ‖w*z‖ ≤ M*N := by
    rw [norm_mul]
    gcongr
    exact a.nonneg
  have m := mul_nonneg a.nonneg b.nonneg
  constructor
  · exact fun x l => (a.step x l).mul (b.step x l)
  · exact fun x l => ((a.next x l).mul (b.step x l)).add ((a.step x l).mul (b.next x l))
  · intro x l
    exact (((a.cont x l).mul (b.step x l).continuousAt).add
      ((a.next x l).continuousAt.mul (b.next x l).continuousAt)).add
      (((a.next x l).continuousAt.mul (b.next x l).continuousAt).add
        ((a.step x l).continuousAt.mul (b.cont x l)))
  · intro x l
    exact (prod _ _ (a.size x l) (b.size x l)).trans (by linarith)
  · intro x l
    apply (norm_add_le _ _).trans
    linarith only [m,prod _ _ (a.first x l) (b.size x l),prod _ _ (a.size x l) (b.first x l)]
  intro x l
  rw [Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
  linarith only [prod _ _ (a.second x l) (b.size x l),prod _ _ (a.first x l) (b.first x l),
    prod _ _ (a.size x l) (b.second x l)]
end Herman
end
end ANNS.ChapterIII.Dynamics
