module

public import ANNS.ChapterI.GreeneGlobalGreen

/-! # Order-zero weak harmonicity and the density correction on charts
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

namespace Beltrami
open RiemannianDensity ChartTangentMaps SmoothBundle.CoordinateCover IsManifold
open scoped Bundle
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Chart n) M]
    [IsManifold 𝓘(ℝ,Chart n) ∞ M]
variable {a p : M} {U K : Set M} {f g : M → ℝ} {y : Chart n}
variable [RiemannianBundle (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable (n) in
def Harmonic (U : Set M) (f : M → ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ,Chart n) 𝓘(ℝ) ∞ f U ∧ EqOn (lap n f) 0 U

theorem Harmonic.mono (hf : Harmonic n U f) (hs : K ⊆ U) :
    Harmonic n K f := ⟨hf.1.mono hs,hf.2.mono hs⟩

variable (n) in
def Weak (U : Set M) (L : Functional M) : Prop := ∀ f,Test n U f → L (lap n f) = 0

variable (n) in
def Bounded (U : Set M) (L : Functional M) : Prop :=
  ∀ K ⊆ U,IsCompact K → ∃ b : ℝ,0 ≤ b ∧ ∀ f,Test n K f →
    ∀ r : ℝ,0 ≤ r → (∀ p,|f p| ≤ r) → |L f| ≤ b * r

variable (n) in
/-- Test densities are divided by the positive chart volume before extension. -/
def inCoordinates (a : M) (L : Functional M) : Functional (Chart n) :=
  L.comp ((transport (chartAt (Chart n) a)).comp (LinearMap.mul ℝ (Chart n → ℝ) (fun y ↦ ((chartOp n a).ρ y)⁻¹)))

theorem inCoordinates_apply {L : Functional M} (a : M) (F : Chart n → ℝ) :
    inCoordinates n a L F =
      L (transport (chartAt (Chart n) a) (fun y ↦ ((chartOp n a).ρ y)⁻¹ * F y)) := rfl

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]

variable (n) in
theorem inverse_density (a : M) :
    ContDiffOn ℝ ∞ (fun y ↦ ((chartOp n a).ρ y)⁻¹) (chartAt (Chart n) a).target :=
  (good n a).density.inv (fun _ hy ↦ ((good n a).positive _ hy).ne')

variable [T2Space M] {L : Functional M}

theorem Bounded.localize (hL : Bounded n U L) (a : M) :
    OrderZero (window n a U) (inCoordinates n a L) := by
  intro D hd hc
  have hs : D ⊆ (chartAt (Chart n) a).target := hd.trans inter_subset_left
  have hm := hc.image_of_continuousOn ((chartAt (Chart n) a).continuousOn_symm.mono hs)
  have hu : (chartAt (Chart n) a).symm '' D ⊆ U := image_subset_iff.mpr fun _ hy ↦ (hd hy).2
  obtain ⟨b,hb,hb'⟩ := hL _ hu hm
  obtain ⟨d,he⟩ := hc.exists_bound_of_continuousOn ((inverse_density n a).continuousOn.mono hs)
  refine ⟨b * |d|,by positivity,?_⟩
  intro F hF ht r hr h
  let G := fun y ↦ ((chartOp n a).ρ y)⁻¹ * F y
  have hg : tsupport G ⊆ D := tsupport_mul_subset_right.trans ht
  have hx : Test n ((chartAt (Chart n) a).symm '' D) (transport (chartAt (Chart n) a) G) :=
    push ((inverse_density n a).mul hF.contDiffOn)
      (hc.of_isClosed_subset (isClosed_tsupport _) hg)
      (fun y hy ↦ ⟨hs (hg hy),mem_image_of_mem _ (hg hy)⟩)
  rw [mul_assoc]
  apply hb' _ hx _ (by positivity)
  intro p
  by_cases hp : p ∈ (chartAt (Chart n) a).source
  · rw [transport_apply hp]
    by_cases hy : chartAt (Chart n) a p ∈ D
    · rw [show G (chartAt (Chart n) a p) = _ * F (chartAt (Chart n) a p) from rfl,abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le ((he _ hy).trans (le_abs_self d)))
        (h _) (abs_nonneg _) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport (show chartAt (Chart n) a p ∉ tsupport G from fun e ↦ hy (hg e)),
        abs_zero]
      positivity
  · rw [transport_outside hp,abs_zero]
    positivity


end Beltrami

end ANNS.GreeneWu
