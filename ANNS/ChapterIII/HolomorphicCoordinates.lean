module

public import ANNS.ChapterIII.NormalMetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # ANNS III.1.25. Holomorphic coordinates, the quadratic estimate and the converse -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

theorem analytic_polynomial_chart (x : H n) (L : H n ≃L[ℂ] H n) (B : Bilin n) :
    ∃ Φ : OpenPartialHomeomorph (H n) (H n),
      (Φ : H n → H n) = polynomial x L.toContinuousLinearMap B ∧
      0 ∈ Φ.source ∧ Φ 0 = x ∧ AnalyticOnNhd ℂ Φ Φ.source ∧ AnalyticOnNhd ℂ Φ.symm Φ.target := by
  let F := polynomial x L.toContinuousLinearMap B
  have hf : ∀ z, AnalyticAt ℂ F z := polynomial_analytic x _ _
  have hj : fderiv ℂ F 0 = L.toContinuousLinearMap := jacobian_zero ..
  have hd : HasStrictFDerivAt F L.toContinuousLinearMap 0 := hj ▸ (hf 0).hasStrictFDerivAt
  let E := hd.toOpenPartialHomeomorph F
  have he : (E : H n → H n) = F := hd.toOpenPartialHomeomorph_coe
  have hm : 0 ∈ E.source := hd.mem_toOpenPartialHomeomorph_source
  have h0 : E 0 = x := by rw [he];exact polynomial_zero ..
  have hi : AnalyticAt ℂ E.symm (E 0) := E.analyticAt_symm' (i := L) hm
    (by rw [he];exact hf _) (by rw [he,hj])
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp hi.eventually_analyticAt
  let G := E.symm.restrOpen U ho
  have ht : E 0 ∈ G.source := ⟨E.map_source hm,hx⟩
  have hs : 0 ∈ G.target := (show G (E 0) = 0 from E.left_inv hm) ▸ G.map_source ht
  exact ⟨G.symm,he,hs,h0,fun z _ ↦ (show AnalyticAt ℂ E z by rw [he]; exact hf _),
    fun _ hz ↦ hu hz.2⟩

theorem remark_1_25 (ha : Smooth a x) (hr : RealNear a x) (hp : (a x).PosDef) :
    extDeriv (form a) x = 0 ↔
      ∃ Φ : OpenPartialHomeomorph (H n) (H n),
        0 ∈ Φ.source ∧ Φ 0 = x ∧
        AnalyticOnNhd ℂ Φ Φ.source ∧ AnalyticOnNhd ℂ Φ.symm Φ.target ∧
        Formula98 (pullMetric a Φ) := by
  constructor
  · intro hc
    obtain ⟨L,B,h⟩ := (lemma_1_9 ha hr hp).mpr hc
    obtain ⟨Φ,he,hs,h0,hf,hi⟩ := analytic_polynomial_chart x L B
    exact ⟨Φ,hs,h0,hf,hi,he.symm ▸ h⟩
  · rintro ⟨Φ,hs,h0,hf,_,hn⟩
    exact (closed_iff_symmetric ha hr).mpr (symmetry_of_formula_98 ha (hf 0 hs) h0 hn)

theorem smooth_near_pull {F : H n → H n} (h0 : F 0 = x) (hf : AnalyticAt ℂ F 0)
    (ha : ∀ᶠ y in 𝓝 x, Smooth a y) :
    ∃ U ∈ 𝓝 (0 : H n), IsOpen U ∧ ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ pullMetric a F z i j) U := by
  subst x
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp
    ((hf.continuousAt.eventually ha).and hf.eventually_analyticAt)
  exact ⟨U,ho.mem_nhds hx,ho,fun i j y hy ↦
    (smooth_pull (hu hy).1 (hu hy).2 i j).contDiffWithinAt⟩

end ANNS.ChapterIII.NormalCoordinates
