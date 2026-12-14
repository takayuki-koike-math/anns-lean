module

public import ANNS.ChapterI.CompactZeroExtension
public import ANNS.ChapterI.ManifoldExteriorLocal
public import ANNS.ChapterI.SingleChartIntegral
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! # Localizing Stokes for actual manifold tangent forms to one chart

Compact support inside a chart gives a smooth compact zero extension of the
actual inverse-tangent coordinates. The coordinate integral of d is zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (c : OpenPartialHomeomorph M (Model n))
    (η : Section (E := Model n) (M := M) n)

theorem coordinate_zero_of_notMem {K : Set M} (hηK : ∀ x ∉ K,η x=0)
    {y : Model n} (hy : c.symm y ∉ K) : coordinate c η y=0 := by
  ext v
  change η (c.symm y) _=0
  rw [hηK _ hy]
  rfl

theorem coordinate_eventually_zero {K : Set M} (hK : IsClosed K)
    (hηK : ∀ x ∉ K,η x=0) {y : Model n} (hy : y ∈ c.target)
    (hyK : c.symm y ∉ K) : coordinate c η =ᶠ[𝓝 y] 0 := by
  have hc := c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hy)
  filter_upwards [hc.eventually (hK.isOpen_compl.mem_nhds hyK)] with z hz
  exact coordinate_zero_of_notMem c η hηK hz

theorem extDeriv_coordinate_zero {K : Set M} (hK : IsClosed K)
    (hηK : ∀ x ∉ K,η x=0) {y : Model n} (hy : y ∈ c.target)
    (hyK : c.symm y ∉ K) : extDeriv (coordinate c η) y=0 := by
  rw [(coordinate_eventually_zero c η hK hηK hy hyK).extDeriv_eq]
  change ExteriorDerivative.alternation _ ℂ n (fderiv ℝ (fun _ : Model n ↦ (0 : Form n)) y)=0
  rw [(hasFDerivAt_const (0 : Form n) y).fderiv,map_zero]

variable [T2Space M] (K : Compacts M) (hKc : (K : Set M) ⊆ c.source)
    (hηK : ∀ x ∉ K,η x=0) (hη : ContDiffOn ℝ ∞ (coordinate c η) c.target)

def coordinateCarrier : Compacts (Model n) :=
  ⟨c '' (K : Set M),K.isCompact.image_of_continuousOn (c.continuousOn.mono hKc)⟩

omit [ChartedSpace (Model n) M] [T2Space M] in
theorem coordinateCarrier_subset : (coordinateCarrier c K hKc : Set (Model n)) ⊆ c.target := by
  rintro _ ⟨x,hx,rfl⟩
  exact c.map_source (hKc hx)

include hηK in
omit [T2Space M] in
theorem coordinate_zero_outside_carrier {y : Model n} (hy : y ∈ c.target)
    (hyK : y ∉ coordinateCarrier c K hKc) : coordinate c η y=0 := by
  apply coordinate_zero_of_notMem c η hηK
  intro hx
  exact hyK ⟨c.symm y,hx,c.right_inv hy⟩

include hη hηK hKc in
omit [T2Space M] in
theorem coordinate_zeroExtension_smooth : ContDiff ℝ ∞ (c.target.indicator (coordinate c η)) :=
  LocalCalculus.contDiff_indicator c.open_target (coordinateCarrier c K hKc).isCompact.isClosed
    (coordinateCarrier_subset c K hKc) hη (fun _ ↦ coordinate_zero_outside_carrier c η K hKc hηK)

include hηK hKc in
omit [T2Space M] in
theorem coordinate_zeroExtension_compact : HasCompactSupport (c.target.indicator (coordinate c η)) :=
  LocalCalculus.hasCompactSupport_indicator (coordinateCarrier c K hKc).isCompact
    (fun _ ↦ coordinate_zero_outside_carrier c η K hKc hηK)

include hη hηK hKc in
omit [T2Space M] in
theorem chart_stokes : (∫ y in c.target,extDeriv (coordinate c η) y (frame n))=0 := by
  let g := c.target.indicator (coordinate c η)
  have hdiff {y : Model n} (hy : y ∈ c.target) : extDeriv g y=extDeriv (coordinate c η) y := by
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  have hsub : tsupport g ⊆ c.target :=
    (LocalCalculus.indicator_tsupport_subset (coordinateCarrier c K hKc).isCompact.isClosed
      (fun _ ↦ coordinate_zero_outside_carrier c η K hKc hηK)).trans
        (coordinateCarrier_subset c K hKc)
  calc
    _=∫ y in c.target,extDeriv g y (frame n) := by
      apply setIntegral_congr_fun c.open_target.measurableSet
      intro y hy
      exact congrArg (fun a ↦ a (frame n)) (hdiff hy).symm
    _=∫ y,extDeriv g y (frame n) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : extDeriv g y=0 := by
        by_contra hn
        exact hy (hsub (ExteriorDerivative.tsupport_extDeriv_subset _ ℂ n g
          (subset_tsupport _ hn)))
      rw [hz]
      rfl
    _=0 := compact_stokes g (coordinate_zeroExtension_smooth c η K hKc hηK hη)
      (coordinate_zeroExtension_compact c η K hKc hηK)

end ANNS.ManifoldExteriorDerivative
