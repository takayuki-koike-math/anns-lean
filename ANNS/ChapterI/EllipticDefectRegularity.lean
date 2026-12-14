module

public import ANNS.ChapterI.EllipticShiftedWeak
public import ANNS.ChapterI.EllipticDistributionBundle

/-! # Regularity of a local L² functional in the orthogonal complement of the shifted range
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

variable (j : C.Index) {K U : Set (Chart n)} {u : Fin r → L2Chart n}

theorem window_equation (he : C.ShiftKernel Q L)
    (hk : K ⊆ (C.chart j).target) (hu : U ⊆ K)
    (hr : ∀ s : C.compactSections,C.InChart j K s.val →
      L s = ∑ a,testPair (u a) (fun y ↦ C.coordinateValue s.val j y a)) :
    SolvesByDuality U (addIdentity (Q.coefficients j)) (fun a ↦ testPair (u a)) 0 := by
  intro T ht hT ψ hf hs
  have h1 := ht.trans hu
  have h2 := h1.trans hk
  obtain ⟨s,hv,hc⟩ := C.lift_test_column j h2 hT ψ hf hs
  let t := C.compactDifferentialOperator Q s + s
  have h3 : C.InChart j K t.val := by
    intro x hx
    have h4 : x ∉ (C.chart j).symm '' T := fun h ↦ hx (image_mono h1 h)
    change C.globalEvaluation x (Q.map s.val + s.val) = 0
    rw [map_add]
    exact (congrArg₂ (·+·) (hv.differential Q hT h2 x h4) (hv x h4)).trans (add_zero _)
  have hz := hr t h3
  rw [show L t = 0 from he s] at hz
  have hψ : (fun a y ↦ C.coordinateValue s.val j y a) = ψ := funext hc
  have hi (a) : (fun y ↦ C.coordinateValue t.val j y a) =
      runSystem (addIdentity (Q.coefficients j)) ψ a := by
    exact (C.shifted_coordinates Q j h2 hT hv a).trans (congrArg
      (fun b ↦ runSystem (addIdentity (Q.coefficients j)) b a) hψ)
  simp_rw [hi] at hz
  rw [← hz]
  simp [testPair]

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem smooth_defect (hm : 0 < m) (hell : C.IsElliptic Q)
    (he : C.ShiftKernel Q L) (hk : K ⊆ (C.chart j).target) {y : Chart n} (hy : y ∈ interior K)
    (hr : ∀ s : C.compactSections,C.InChart j K s.val →
      L s = ∑ a,testPair (u a) (fun z ↦ C.coordinateValue s.val j z a)) :
    SmoothNearL2 u y :=
  smooth_L2_of_duality isOpen_interior hy hm
    ((C.ellipticAt_chart Q hell j (hk (interior_subset hy))).addIdentity hm)
    (SmoothCoefficients.addIdentity (fun z a b ↦ (Q.smooth j z a b).mono (interior_subset.trans hk)))
    (fun _ ↦ contDiffOn_const) (C.window_equation Q L j he hk interior_subset hr)

end ANNS.SmoothBundle.CoordinateCover
