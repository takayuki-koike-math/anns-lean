module

public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterI.EllipticChartFourier

/-! # ANNS III.2.154. Real charts and the complex structure in Greene–Wu coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ComplexTangent ComplexGeometry Filter Set
open scoped ContDiff Manifold Topology
abbrev R (n : ℕ) := ANNS.EllipticLocal.Chart (2*n)
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

def E (n : ℕ) : H n ≃L[ℝ] R n :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [← Module.finrank_mul_finrank ℝ ℂ (H n), Complex.finrank_real_complex]
    simp [H, R, ANNS.EllipticLocal.Chart])

def J (n : ℕ) : R n →L[ℝ] R n :=
  (E n).toContinuousLinearMap.comp
    (((Complex.I • ContinuousLinearMap.id ℂ (H n)).restrictScalars ℝ).comp
      (E n).symm.toContinuousLinearMap)

theorem rotate (z : H n) : J n (E n z) = E n (Complex.I • z) := by
  simp [J]

theorem rotate_twice (v : R n) : J n (J n v) = -v := by
  obtain ⟨z,rfl⟩ := (E n).surjective v
  rw [rotate,rotate,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

def coord (x : X) := (d.coord x).transHomeomorph (E n).toHomeomorph

@[instance_reducible] def charted : ChartedSpace (R n) X where
  atlas := range (coord d)
  chartAt := coord d
  mem_chart_source := d.mem
  chart_mem_atlas x := ⟨x,rfl⟩

theorem real :
    letI := charted d
    IsManifold 𝓘(ℝ,R n) ∞ X := by
  let := charted d
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩ z hz
  have ha := (Atlas.Pure.transition (d.admitted p) (d.admitted q)).forward
    ((E n).symm z) ⟨hz.1.1,hz.1.2⟩
  exact (((E n).contDiff.contDiffAt.comp _
    (ha.contDiffAt.restrict_scalars ℝ)).comp z
      (E n).symm.contDiff.contDiffAt).contDiffWithinAt

theorem commute (p q : X) {z : R n} (hz : z ∈ ((coord d p).symm.trans (coord d q)).source)
    (v : R n) :
    fderiv ℝ (coord d q ∘ (coord d p).symm) z (J n v) =
      J n (fderiv ℝ (coord d q ∘ (coord d p).symm) z v) := by
  let t := ((d.coord p).symm.trans (d.coord q))
  have ha : AnalyticAt ℂ t ((E n).symm z) :=
    (Atlas.Pure.transition (d.admitted p) (d.admitted q)).forward
      ((E n).symm z) ⟨hz.1,hz.2⟩
  have he := ((E n).hasFDerivAt.comp _ (ha.differentiableAt.hasFDerivAt.restrictScalars ℝ)).comp
    z (E n).symm.hasFDerivAt
  change fderiv ℝ (((E n) ∘ t) ∘ (E n).symm) z (J n v) =
    J n (fderiv ℝ (((E n) ∘ t) ∘ (E n).symm) z v)
  rw [he.fderiv]
  obtain ⟨w,rfl⟩ := (E n).surjective v
  rw [rotate]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply,rotate]
  exact congrArg (E n) (map_smul (fderiv ℂ t ((E n).symm z)) Complex.I w)

end ANNS.ChapterIII.QConvexity.RealModel

