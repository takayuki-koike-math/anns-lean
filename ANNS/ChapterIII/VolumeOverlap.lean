module

public import ANNS.ChapterIII.HermitianChartMeasure

/-! # ANNS III.2.105. Agreement of chart measures by (124) and the metric change in (140) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open OneOne Bidegree NormalCoordinates Complex
open scoped Matrix ComplexOrder ComplexConjugate

namespace HodgeVolume

open MeasureTheory TopologicalSpace Atlas Atlas.Pure HolBundle.Presentation
open scoped ENNReal

variable {A : Atlas X} {b : A.Pure n}
    {c : OpenPartialHomeomorph X (H m)} {d : OpenPartialHomeomorph X (H k)}
    {S T : Set X} {x : X} (g : Fundamental.Metric b)

theorem factor_change {c d : OpenPartialHomeomorph X (H n)}
    (hc : A.Admits ⟨n,c⟩) (hd : A.Admits ⟨n,d⟩)
    {z : H n} (hz : z ∈ (between c d).source) :
    factor g c z = |(fderiv ℝ (between c d) z).det| * factor g d (between c d z) := by
  have hf := ((Atlas.Pure.transition hc hd).forward _ hz).differentiableAt
  have he : (fderiv ℝ (between c d) z).det = ‖(Jacobian.hol (between c d) z).det‖ ^ 2 :=
    Jacobian.formula_124 hf
  rw [factor,factor,baseEntries_eq,baseEntries_eq,b.matrix_change g.val hc hd hz,
    pullMetric,FiberHodge.det_pull,Complex.re_ofReal_mul,he,abs_of_nonneg (sq_nonneg _),
    Complex.normSq_eq_norm_sq,mul_left_comm]
  rfl

variable [MeasurableSpace X] [BorelSpace X]

theorem patch_compatible (hc : A.Admits ⟨m,c⟩) (hd : A.Admits ⟨k,d⟩)
    (hs : MeasurableSet S) (he : S ⊆ c.source) (hf : S ⊆ d.source) :
    patch g c S = patch g d S := by
  rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
  · simp
  have h₁ := dim_target hc (c.map_source (he hx)) b
  have h₂ := dim_target hd (d.map_source (hf hx)) b
  subst m
  subst k
  have hk : c '' S ⊆ (between c d).source := by
    rintro _ ⟨y,hy,rfl⟩
    exact at_point (he hy) (hf hy)
  have hi : between c d '' (c '' S) = d '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun y hy ↦ trans_at (he hy) d
  rw [patch_set g c hs he,patch_set g d hs hf,← hi]
  let e := between c d
  have ht := Atlas.Pure.transition hc hd
  have hder (z) (hz : z ∈ c '' S) :
      HasFDerivWithinAt e (fderiv ℝ e z) (c '' S) z :=
    ((ht.forward z (hk hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have hm := measurable_image c hs he
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume hm hder
    (e.injOn.mono hk)]
  apply setLIntegral_congr_fun hm
  intro z hz
  dsimp only [e]
  rw [factor_change g hc hd (hk hz),ENNReal.ofReal_mul (abs_nonneg _)]

end HodgeVolume

end ANNS.ChapterIII.ComplexGeometry
