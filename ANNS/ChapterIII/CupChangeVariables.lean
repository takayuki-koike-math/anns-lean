module

public import ANNS.ChapterIII.CupJacobian

/-! # ANNS III.2, (202)–(203). Change of variables for a signed embedded top simplex -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : Type} [TopologicalSpace M] {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

open ComplexGeometry.Atlas.Paired
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open ComplexGeometry.HodgeVolume
open Bidegree.FiberHodge

/-- The chart orientation is the sign of the real Jacobian on the
interior. No nonsingularity hypothesis is required on the boundary. -/
def Oriented (σ : ModelSpace p → H n) (o : ℤ) : Prop :=
  ∃ e : p = n*2, ∀ x ∈ interior (simplex (n*2)),
    0 < (o : ℝ) * jac (e ▸ σ : ModelSpace (n*2) → H n) x

theorem coord_image (σ : Model n → H n) (S : Set (Model n)) :
    join n ⁻¹' (σ '' S) = coordinateMap σ '' S := by
  ext y
  constructor
  · rintro ⟨x,hx,he⟩
    exact ⟨x,hx,by rw [coordinateMap,Function.comp_apply,he,
      ContinuousLinearEquiv.symm_apply_apply]⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,hx,by rw [coordinateMap,Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply]⟩

theorem absolute_det {o : ℤ} {d : ℝ} (ho : o = 1 ∨ o = -1) (hd : 0 < (o:ℝ) * d)
    (z : ℂ) : |d| • z = o • d • z := by
  rcases ho with rfl|rfl
  · simp only [Int.cast_one,one_mul] at hd
    rw [one_smul,abs_of_pos hd]
  · simp only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_pos] at hd
    rw [neg_one_smul,abs_of_neg hd,neg_smul]

theorem integral_image (σ : Model n → H n) (h : Near σ Ω)
    (hi : InjOn σ (simplex (n*2))) (g : H n → ℂ) :
    (∫ x in σ '' simplex (n*2),g x) =
      ∫ x in simplex (n*2),|jac σ x| • g (σ x) := by
  have hm : MeasurableEmbedding (join n) := (join n).toHomeomorph.measurableEmbedding
  have hd : ∀ x ∈ simplex (n*2),
      HasFDerivWithinAt (coordinateMap σ) (fderiv ℝ (coordinateMap σ) x) (simplex (n*2)) x :=
    fun _ hx => (coord_hasDeriv h hx).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hin : InjOn (coordinateMap σ) (simplex (n*2)) :=
    (join n).symm.injective.comp_injOn hi
  rw [← (paired_lebesgue n).setIntegral_preimage_emb hm,coord_image,
    integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume
      (simplex_isCompact _).measurableSet hd hin]
  apply setIntegral_congr_fun (simplex_isCompact _).measurableSet
  intro x _
  simp only [coordinateMap,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem signed_integral {σ : ModelSpace p → H n} (h : Near σ Ω)
    (hi : InjOn σ (simplex p)) {o : ℤ} (hu : o = 1 ∨ o = -1) (ho : Oriented σ o)
    (η : Local Ω) :
    (∫ z in σ '' simplex p, 2 ^ n * Bidegree.density n (Bidegree.evaluate Ω z η)) =
      o • localIntegral σ η := by
  obtain ⟨rfl,hj⟩ := ho
  rw [integral_image σ h hi,localIntegral,zsmul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [simplex_ae_mem_interior _] with x hx
  rw [absolute_det hu (hj x hx),zsmul_eq_mul,← signed_density h (interior_subset hx)]
  rfl

end ANNS.ChapterIII.IntersectionCup
