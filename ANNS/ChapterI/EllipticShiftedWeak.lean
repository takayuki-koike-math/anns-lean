module

public import ANNS.ChapterI.EllipticTestOn
public import ANNS.ChapterI.EllipticIdentityShift
public import ANNS.ChapterI.EllipticFrameFormula
public import ANNS.ChapterI.DifferentialOperatorSupport

/-! # Test the shifted kernel in a coordinate frame by lifting arbitrary compactly supported columns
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [T2Space M] {m : ℕ} (Q : C.DifferentialOperator m)
    (L : C.compactSections →ₗ[ℂ] ℂ)

def ShiftKernel : Prop := ∀ s : C.compactSections,L (C.compactDifferentialOperator Q s + s) = 0

variable (j : C.Index) {K : Set (Chart n)}

omit [T2Space M] [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem shifted_coordinates (hk : K ⊆ (C.chart j).target) (hK : IsCompact K)
    {s : C.compatible} (hs : C.InChart j K s) (a : Fin r) :
    (fun y ↦ C.coordinateValue (Q.map s + s) j y a) =
      runSystem (addIdentity (Q.coefficients j)) (fun b y ↦ C.coordinateValue s j y b) a := by
  have hh (b : Fin r) : tsupport (fun y ↦ C.coordinateValue s j y b) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    exact hy (C.coordinate_inChart j hs b _ hn hk)
  funext y
  by_cases hy : y ∈ (C.chart j).target
  · change (C.coordinateValue (Q.map s) j y + C.coordinateValue s j y) a =
      applyOperator (addIdentity (Q.coefficients j)) (C.coordinateValue s j) y a
    rw [addIdentity_apply,Q.expression _ _ _ hy]
  · have hz := image_eq_zero_of_notMem_tsupport (fun h ↦ hy
      (hk (run_support (addIdentity (Q.coefficients j)) hK.isClosed hh a h)))
    exact ((Q.map s+s).val j a).property.2 y hy |>.trans hz.symm

theorem lift_test_column (hk : K ⊆ (C.chart j).target) (hK : IsCompact K)
    (ψ : Fin r → Chart n → ℂ) (hψ : ∀ a,ContDiff ℝ ∞ (ψ a))
    (hs : ∀ a,tsupport (ψ a) ⊆ K) :
    ∃ s : C.compactSections,C.InChart j K s.val ∧ ∀ a,(fun y ↦ C.coordinateValue s.val j y a) = ψ a := by
  let f := fun y a ↦ ψ a y
  have ht : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hn
    exact hy (funext fun a ↦ (show ψ a y = 0 from image_eq_zero_of_notMem_tsupport (fun h ↦ hn (hs a h))))
  have hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) ht
  have hf : ContDiff ℝ ∞ f := contDiff_pi.mpr hψ
  refine ⟨C.localizedTest j f hf hc (ht.trans hk),?_,?_⟩
  · intro x hx
    exact C.localizedTest_supported j f hf hc (ht.trans hk) x
      (fun h ↦ hx (image_mono ht h))
  · intro a
    funext y
    by_cases hy : y ∈ (C.chart j).target
    · rw [C.localizedTest_coordinate j f hf hc (ht.trans hk) hy]
    exact (((C.localizedTest j f hf hc (ht.trans hk)).val.val j a).property.2 y hy).trans
      (image_eq_zero_of_notMem_tsupport fun h ↦ hy (hk (hs a h))).symm

end ANNS.SmoothBundle.CoordinateCover
