module

public import ANNSUedaBridge.DivergentFormal
public import ANNS.ChapterIII.FiberPowerPullback

/-! # ANNS IV.3.4. Full Taylor expansion under u = w^m, including all complementary degrees. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Kazama
namespace LinearTube
namespace PowerGerm
variable {A D T : Opens ℂ} {m i j : ℕ} (hm : 0 < m)

def sparse (m : ℕ) (a : ℤ → ℂ) :=
  Function.extend (fun n : ℤ => m*n) a (fun _ => 0)

include hm in
theorem sparse_apply (a : ℤ → ℂ) (n : ℤ) :
    sparse m a (m*n) = a n :=
  (mul_right_injective₀ (show (m:ℤ) ≠ 0 by omega)).extend_apply a _ n

theorem sparse_zero (a : ℤ → ℂ) (n : ℤ) (hn : ¬ (m:ℤ) ∣ n) :
    sparse m a n = 0 :=
  Function.extend_apply' a _ n (fun ⟨k,e⟩ => hn ⟨k,e.symm⟩)

include hm in
theorem reindex (z c : ℂ) (a : ℤ → ℂ)
    (h : HasSum (fun n : ℤ => a n * (z^m)^n) c) :
    HasSum (fun n : ℤ => sparse m a n * z^n) c := by
  have t := mul_right_injective₀ (show (m:ℤ) ≠ 0 by omega)
  apply (t.hasSum_iff ?_).mp
  · exact h.congr_fun (fun n => by
      rw [Function.comp_apply,sparse_apply hm a n,zpow_mul,zpow_natCast])
  intro n hn
  exact (congrArg (· * z^n) (sparse_zero a n
    (fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩))).trans (zero_mul _)

theorem expansion_power (r : Radial A) (q : Radial (powerImage A hm))
    (f : Space (powerImage A hm)) :
    expand A (extend (values A (powerPull A hm f))) =
      sparse m (expand (powerImage A hm) (extend (values _ f))) := by
  apply (r.series (analytic (powerPull A hm f)) r.base).unique _ r.base.1
  intro z hz
  have e := r.circle r.base hz
  have t := q.sum (analytic f) (power_mem hm e)
  rw [extend_eq _ e,powerPull_eval]
  rw [extend_eq _ (power_mem hm e)] at t
  exact reindex hm z _ _ t

theorem coefficient_power (r : Radial A) (q : Radial (powerImage A hm))
    (f : Space (powerImage A hm)) (n : ℕ) :
    expand A (extend (values A (powerPull A hm f))) ((m:ℤ) * n) = coeff q n f := by
  rw [expansion_power hm r q,sparse_apply hm,coeff_apply]

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
