module

public import ANNS.ChapterIII.ClosedMetric
public import ANNS.ChapterIII.QuadraticChart
public import ANNS.ChapterIII.EuclideanOrder

/-! # ANNS III.1.9. Closedness at one point and the quadratic normal form -/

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

theorem normalized_linear {A : Mat n} (hp : A.PosDef) :
    ∃ L : H n ≃L[ℂ] H n, ∀ u v, h A (L u) (L v) = h 1 u v := by
  obtain ⟨M,hM,he⟩ := formula_97 hp
  refine ⟨(M.toLinearEquiv' hM.invertible).toContinuousLinearEquiv,fun u v ↦ ?_⟩
  change h A (M *ᵥ u) (M *ᵥ v) = _
  rw [← h_pull,he]

theorem correction_normal (ha : Smooth a x) (hr : RealNear a x) (hs : SymmetricJet a x)
    (L : Map n) (hn : ∀ u v, h (a x) (L u) (L v) = h 1 u v) :
    NormalAtZero (pullMetric a (polynomial x L (correction a x L))) := by
  let F := polynomial x L (correction a x L)
  have h0 : F 0 = x := polynomial_zero ..
  have hf : AnalyticAt ℂ F 0 := polynomial_analytic ..
  have hl : fderiv ℂ F 0 = L := jacobian_zero ..
  have hs' : fderiv ℂ (fderiv ℂ F) 0 = correction a x L :=
    polynomial_second _ _ (correction_symm hs L)
  have ha' : Smooth a (F 0) := h0.symm ▸ ha
  have hr' : RealNear a (F 0) := h0.symm ▸ hr
  change NormalAtZero (pullMetric a F)
  refine normal_of_jet (smooth_pull ha' hf) (real_pull hr' hf.continuousAt) ?_ ?_
  · ext i j
    rw [pullMetric_apply,hl,h0,hn,h_e]
  · intro u v w
    rw [jet_pull ha' hf,hl,hs',h0,correction_cancel a x L hn,add_neg_cancel]

theorem symmetry_of_formula_98 (ha : Smooth a x) {F : H n → H n}
    (hf : AnalyticAt ℂ F 0) (h0 : F 0 = x) (hn : Formula98 (pullMetric a F)) :
    SymmetricJet a x := by
  have hz := formula_98.mp hn
  have hJ : IsUnit (jacobian F 0) := isUnit_of_pull_one (A := a (F 0)) hz.value
  have hi : Function.Injective (fderiv ℂ F 0) := by
    intro u v he
    apply Matrix.mulVec_injective_of_isUnit hJ
    rw [jacobian,LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec]
    exact he
  have hs : Function.Surjective (fderiv ℂ F 0) :=
    LinearMap.surjective_of_injective (f := (fderiv ℂ F 0).toLinearMap) hi
  subst x
  exact symmetry_of_normal ha hf hs hz

/-- A continuous linear equivalence gives the invertible coefficient matrix.
The coefficients b are displayed by polynomial_coordinates. -/
theorem lemma_1_9 (ha : Smooth a x) (hr : RealNear a x) (hp : (a x).PosDef) :
    (∃ (L : H n ≃L[ℂ] H n) (B : Bilin n),
      Formula98 (pullMetric a (polynomial x L.toContinuousLinearMap B))) ↔
    extDeriv (form a) x = 0 := by
  rw [closed_iff_symmetric ha hr]
  constructor
  · rintro ⟨L,B,hn⟩
    exact symmetry_of_formula_98 ha (polynomial_analytic ..) (polynomial_zero ..) hn
  · intro hs
    obtain ⟨L,hn⟩ := normalized_linear hp
    exact ⟨L,correction a x L.toContinuousLinearMap,
      formula_98.mpr (correction_normal ha hr hs _ hn)⟩

end ANNS.ChapterIII.NormalCoordinates
