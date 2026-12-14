module

public import ANNS.ChapterI.GreeneDensityEnergy

/-! # Formal transposition really is the same density-weighted differential operator
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

theorem pair_flip (F G : Chart n → ℂ) : densityPair F G = densityPair G F := by
  simp only [densityPair,mul_comm]

theorem Model.transpose (B : Model P U) (h : P.Good U) (ho : IsOpen U)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ U) :
    EqOn (transposeSystem B.A (fun _ ↦ F) 0) (P.divergenceForm F) U := by
  refine EqOn.trans ?_ (B.action F hf)
  refine density_unique ho (smooth_transpose_test ho B.smooth hs hc
    (fun _ ↦ hf) (fun _ ↦ Subset.rfl) 0).contDiffOn (B.smooth.entry_smooth ho 0 0 hf) ?_
  intro G hg hd ht
  have he := density_transpose_system ho B.smooth (fun _ ↦ hg.contDiffOn)
    (fun _ ↦ hf) (fun _ ↦ hc) (fun _ ↦ hs)
  simp only [Fin.sum_univ_one] at he
  rw [pair_flip,he,density_local (B.run ho Subset.rfl hg.contDiffOn 0) hs,
    h.green_swap ho hg hd ht hf hc hs,density_local (B.action F hf) ht]

theorem rd_project (p : ℂ →L[ℝ] ℝ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (i : Fin n) :
    EqOn (rd i (fun x ↦ p (F x))) (fun x ↦ p (diff [i] F x)) U := by
  intro y hy
  have hd := (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
  exact congrArg (fun z : Chart n →L[ℝ] ℝ ↦ z (Pi.basisFun ℝ (Fin n) i))
    ((p.hasFDerivAt.comp y hd.hasFDerivAt).fderiv)

theorem Good.project (h : P.Good U) (p : ℂ →L[ℝ] ℝ) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (hx : x ∈ U) :
    p (P.divergenceForm F x) = P.ρ x * P.delta (fun y ↦ p (F y)) x := by
  simp only [divergenceForm,Divergence.delta,map_neg,map_sum,
    ← mul_assoc,mul_neg,mul_inv_cancel₀ (h.positive x hx).ne',neg_one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he : (fun y ↦ p (P.cFlux F i j y)) =ᶠ[𝓝 x] P.flux (fun y ↦ p (F y)) i j := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have hd : rd j (fun z ↦ p (F z)) y = p (diff [j] F y) := rd_project p ho hf j hy
    simp only [Divergence.cFlux,Divergence.flux,hd,← Complex.real_smul,map_smul,smul_eq_mul]
  exact (rd_project p ho (h.cFlux ho hf i j) i hx).symm.trans ((rd_congr he i).eq_of_nhds)

end Divergence

end ANNS.GreeneWu
