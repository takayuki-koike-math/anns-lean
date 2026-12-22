module

public import ANNSUedaBridge.DivergentFormal

/-! # ANNS IV.3.4. The analytic image contains all polynomials and is dense in the formal coefficients. -/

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

def power (n : ℕ) : O hm :=
  ofDisc hm 0 (polynomialMap _ (Polynomial.X ^ n))

theorem power_coeff (n k : ℕ) : formal hm (power hm n) k = if k = n then 1 else 0 := by
  let r := isRadial hm 0
  let f := polynomialMap (ball hm 0) (Polynomial.X ^ n)
  let a := fun i : ℤ => if i = (n : ℤ) then (1 : ℂ) else 0
  have s : SeriesOn (baseRadius (ball hm 0))
      (extend (values (ball hm 0) f)) a := by
    intro z hz
    rw [extend_eq _ (r.circle r.base hz)]
    have e : values _ f ⟨z,r.circle r.base hz⟩ = a (n:ℤ) * z^(n:ℤ) := by
      unfold f
      rw [polynomialMap_eval,Polynomial.eval_pow,Polynomial.eval_X,zpow_natCast]
      simp [a]
    rw [e]
    exact hasSum_single _ (fun i hi => by simp [a,hi])
  have H := (r.series (analytic f) r.base).unique s r.base.1
  change formal hm (ofDisc hm 0 f) k = _
  rw [formal_apply,H]
  simp [a]

/-- The first N coefficients of any formal series are realized by one
polynomial in the torsion coordinate. -/
def partialSum (a : ℕ → ℂ) (N : ℕ) : O hm :=
  ∑ i ∈ Finset.range N,a i • power hm i

theorem partialSum_apply (a : ℕ → ℂ) (N k : ℕ) (h : k < N) :
    formal hm (partialSum hm a N) k = a k := by
  simp only [partialSum,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,power_coeff]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
  · simp
  intro i _ he
  simp [Ne.symm he]

theorem dense : DenseRange (formal hm) := by
  intro a
  have e : Tendsto (fun n => formal hm (partialSum hm a n)) atTop (𝓝 a) :=
    tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr'
      ((eventually_gt_atTop k).mono fun n h => (partialSum_apply hm a n k h).symm)
  exact mem_closure_of_tendsto e (Eventually.of_forall (fun _ => ⟨_,rfl⟩))

end PowerGerm
end LinearTube
end
end ANNS.ChapterIV.JetTopology
