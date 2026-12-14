module

public import ANNS.ChapterI.LocalDiffeomorphismForms
public import ANNS.ChapterI.CompactDeRhamQuotient

/-! # Actual compact test forms under local diffeomorphisms

Compact support is transported inside the source. This proves smoothness
of extension by zero across the boundary; a globally defined smooth
extension of the coordinate change is not required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology TopologicalSpace
open scoped ContDiff Distributions

namespace ANNS.LocalDiffeomorphism

variable {E V F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

def forgetTest (U : Opens E) (p : ℕ) : CompactDeRham.Space (F := F) U p →ₗ[ℂ]
    OpenDeRham.Space (F := F) U p where
  toFun η := ⟨η,η.contDiff.contDiffOn,η.zero_on_compl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem forgetTest_injective (U : Opens E) (p : ℕ) :
    Injective (forgetTest (F := F) U p) := by
  intro η θ h
  apply TestFunction.ext
  intro x
  exact congrArg (fun α : OpenDeRham.Space (F := F) U p ↦ α x) h

theorem forgetTest_d (U : Opens E) (p : ℕ) (η : CompactDeRham.Space (F := F) U p) :
    forgetTest U (p+1) (CompactDeRham.d U p η)=OpenDeRham.d U p (forgetTest U p η) := by
  apply OpenEuclideanForms.ext_of_eqOn U
  intro x hx
  change ExteriorDerivative.testD E F p U η x=OpenEuclideanForms.d U (forgetTest U p η) x
  rw [ExteriorDerivative.testD_apply,OpenEuclideanForms.d_apply_mem U _ hx]
  rfl

variable (e : OpenPartialHomeomorph E V) (he : ContDiffOn ℝ ∞ e e.source)

def testPullbackOpen (p : ℕ) : CompactDeRham.Space (F := F) (target e) p →ₗ[ℂ]
    OpenDeRham.Space (F := F) (source e) p :=
  (openPullback e he p).comp (forgetTest (target e) p)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  he in
def inverseCompact (K : Compacts V) (hK : (K : Set V) ⊆ e.target) : Compacts E :=
  ⟨e.symm '' (K : Set V),K.isCompact.image_of_continuousOn (e.symm.continuousOn.mono hK)⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [NormedSpace ℝ E] [NormedSpace ℝ V] he in
theorem inverseCompact_subset (K : Compacts V) (hK : (K : Set V) ⊆ e.target) :
    (inverseCompact e K hK : Set E) ⊆ e.source := by
  rintro _ ⟨y,hy,rfl⟩
  exact e.map_target (hK hy)

theorem testPullbackOpen_zero_outside (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p)
    {x : E} (hx : x ∉ e.symm '' tsupport η) : testPullbackOpen e he p η x=0 := by
  by_cases hxs : x ∈ e.source
  · have hn : e x ∉ tsupport η := fun h ↦ hx ⟨e x,h,e.left_inv hxs⟩
    change openPullback e he p (forgetTest (target e) p η) x=0
    rw [openPullback_apply e he p _ hxs]
    change (η (e x)).compContinuousLinearMap (fderiv ℝ e x)=0
    rw [image_eq_zero_of_notMem_tsupport hn]
    ext v
    rfl
  · exact OpenEuclideanForms.apply_notMem (source e) _ hxs

theorem testPullbackOpen_tsupport (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p) :
    tsupport (testPullbackOpen e he p η : E → _) ⊆ e.symm '' tsupport η := by
  apply closure_minimal
  · intro x hx
    by_contra hn
    exact hx (testPullbackOpen_zero_outside e he p η hn)
  · exact (η.hasCompactSupport.image_of_continuousOn (e.symm.continuousOn.mono η.tsupport_subset)).isClosed

theorem testPullbackOpen_smooth (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p) :
    ContDiff ℝ ∞ (testPullbackOpen e he p η : E → _) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ e.source
  · exact (testPullbackOpen e he p η).property.1.contDiffAt (e.open_source.mem_nhds hx)
  · let K : Compacts V := ⟨tsupport η,η.hasCompactSupport⟩
    have hn : x ∉ inverseCompact e K η.tsupport_subset := fun h ↦
      hx (inverseCompact_subset e K η.tsupport_subset h)
    have hz : (testPullbackOpen e he p η : E → _)=ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(inverseCompact e K η.tsupport_subset).isCompact.isClosed.isOpen_compl.mem_nhds hn] with y hy
      exact testPullbackOpen_zero_outside e he p η hy
    exact contDiffAt_const.congr_of_eventuallyEq hz

def testPullback (p : ℕ) : CompactDeRham.Space (F := F) (target e) p →ₗ[ℂ]
    CompactDeRham.Space (F := F) (source e) p where
  toFun η := ⟨testPullbackOpen e he p η,testPullbackOpen_smooth e he p η,
    (η.hasCompactSupport.image_of_continuousOn (e.symm.continuousOn.mono η.tsupport_subset)).of_isClosed_subset
      (isClosed_tsupport _) (testPullbackOpen_tsupport e he p η),by
        rintro x hx
        obtain ⟨y,hy,rfl⟩ := testPullbackOpen_tsupport e he p η hx
        exact e.map_target (η.tsupport_subset hy)⟩
  map_add' η θ := TestFunction.ext (fun x ↦ congrArg
    (fun α : OpenDeRham.Space (F := F) (source e) p ↦ α x) ((testPullbackOpen e he p).map_add η θ))
  map_smul' c η := TestFunction.ext (fun x ↦ congrArg
    (fun α : OpenDeRham.Space (F := F) (source e) p ↦ α x) ((testPullbackOpen e he p).map_smul c η))

theorem testPullback_forget (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p) :
    forgetTest (source e) p (testPullback e he p η)=
      openPullback e he p (forgetTest (target e) p η) := rfl

theorem testPullback_apply (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p)
    {x : E} (hx : x ∈ e.source) :
    testPullback e he p η x=(η (e x)).compContinuousLinearMap (fderiv ℝ e x) :=
  openPullback_apply e he p (forgetTest (target e) p η) hx

theorem testPullback_d (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p) :
    testPullback e he (p+1) (CompactDeRham.d (target e) p η)=
      CompactDeRham.d (source e) p (testPullback e he p η) := by
  apply forgetTest_injective (source e) (p+1)
  rw [testPullback_forget,forgetTest_d,openPullback_d,forgetTest_d,testPullback_forget]

theorem testPullback_inverse (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (p : ℕ) (η : CompactDeRham.Space (F := F) (target e) p) :
    testPullback e.symm hi p (testPullback e he p η)=η := by
  apply forgetTest_injective (target e) p
  change openPullback e.symm hi p (openPullback e he p (forgetTest (target e) p η))=forgetTest (target e) p η
  exact openPullback_inverse e he hi p (forgetTest (target e) p η)

end ANNS.LocalDiffeomorphism
