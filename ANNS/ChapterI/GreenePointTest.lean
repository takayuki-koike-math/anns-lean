module

public import ANNS.ChapterI.GreenePointScale

/-! # Lifting real germs to a fixed complex test stage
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

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}

variable {U : Set (Chart n)} {f : Chart n → ℝ}

theorem test_germ (hx : x ∈ interior (D : Set (Chart n))) (ho : IsOpen U) (hx' : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ b : SmoothSupported.Space D,(b : Chart n → ℂ) =ᶠ[𝓝 x] (fun y ↦ (f y : ℂ)) := by
  obtain ⟨a,ha,_,hs,he⟩ := real_cutoff (ho.inter isOpen_interior)
    (singleton_subset_iff.mpr ⟨hx',hx⟩) isCompact_singleton
  have hg : ContDiff ℝ ∞ (fun y ↦ a y * f y) :=
    real_smooth_global ho (ha.contDiffOn.mul hf)
      (tsupport_mul_subset_left.trans (hs.trans inter_subset_left))
  let b : SmoothSupported.Space D :=
    ⟨fun y ↦ ((a y * f y : ℝ) : ℂ),Complex.ofRealCLM.contDiff.comp hg,fun y hy ↦ by
      have h0 := image_eq_zero_of_notMem_tsupport (f := a) (x := y)
        (fun h ↦ hy (interior_subset (hs h).2))
      simp [h0]⟩
  refine ⟨b,?_⟩
  filter_upwards [he x (mem_singleton _)] with y hy
  change ((a y * f y : ℝ) : ℂ) = _
  simp [hy]

def RealGerm (b : SmoothSupported.Space D) (x : Chart n) (f : Chart n → ℝ) : Prop :=
  (fun y ↦ (b y).re) =ᶠ[𝓝 x] f

theorem real_germ (hx : x ∈ interior (D : Set (Chart n))) (ho : IsOpen U) (hx' : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) : ∃ b : SmoothSupported.Space D,RealGerm b x f := by
  obtain ⟨b,hb⟩ := test_germ hx ho hx' hf
  exact ⟨b,hb.mono fun _ hy ↦ congrArg Complex.re hy⟩

def PointOrder (T : SmoothSupported.Space D →L[ℝ] ℝ) (x : Chart n) (i : Fin n) (k : ℕ) :
    Prop :=
  ∀ (b : SmoothSupported.Space D) (f : Chart n → ℝ) (U : Set (Chart n)),IsOpen U → x ∈ U →
    ContDiffOn ℝ ∞ f U → RealGerm b x (fun y ↦ affine i x y ^ k * f y) → T b = 0

end ANNS.GreeneWu
