module

public import ANNS.ChapterI.EllipticFrameFormula

/-! # Bounded test families lifted from a local metric window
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
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {U K : Set (Chart n)} {ψ : Fin r → ℕ → Chart n → ℂ}
    {D : Chart n → Fin r → Fin r → ℂ} [T2Space M]

theorem lift_interior_tests (i : P.Index) (hu : U ⊆ C.weightWindow P i)
    (ht : InteriorTests U m ψ) :
    ∃ K ⊆ U, IsCompact K ∧ ∃ s : ℕ → C.compatible,∀ᶠ t in atTop,
      C.InChart (P.chart i) K (Q.map (s t)) ∧
      ∀ a, (fun y ↦ C.coordinateValue (Q.map (s t)) (P.chart i) y a) =
        operatorFamily (Q.coefficients (P.chart i)) ψ a t := by
  classical
  obtain ⟨hb,K,hk,hK,hs⟩ := ht
  have he (t : ℕ) (ht : ∀ b,tsupport (ψ b t) ⊆ K) :=
    C.lift_local_test P i (hk.trans hu) hK (fun b ↦ ψ b t) (fun b ↦ (hb b).smooth t) ht
  let s := fun t ↦ if ht : ∀ b,tsupport (ψ b t) ⊆ K then (he t ht).choose else 0
  have hc : K ⊆ (C.chart (P.chart i)).target := (hk.trans hu).trans inter_subset_left
  refine ⟨K,hk,hK,s,?_⟩
  filter_upwards [hs] with t ht
  rw [show s t = _ from dite_eq_left ht]
  obtain ⟨h₁,h₂⟩ := (he t ht).choose_spec
  exact ⟨h₁.differential Q hK hc,C.test_output_coordinate Q _ t hc ht _ h₂⟩

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] [T2Space M] in
theorem frame_test_energy (i : P.Index) (hu : U ⊆ C.weightWindow P i)
    (hD : FrameWeight U D) (he : C.FrameFormula P e (P.chart i) U D)
    (ht : InteriorTests U m ψ) (hk : K ⊆ U) (hK : IsCompact K) {s : ℕ → C.compatible}
    (hs : ∀ᶠ t in atTop,C.InChart (P.chart i) K (Q.map (s t)) ∧
      ∀ a, (fun y ↦ C.coordinateValue (Q.map (s t)) (P.chart i) y a) =
        operatorFamily (Q.coefficients (P.chart i)) ψ a t)
    (σ : ℕ → ℂ) (hσ : Tendsto σ atTop (𝓝 0)) :
    Tendsto (fun t ↦ (starRingEnd ℂ) (σ t) * inner ℂ (e (C.sobolevInclusion P 0 (Q.map (s t))))
      (e (C.sobolevInclusion P 0 (Q.map (s t))))) atTop (𝓝 0) := by
  have hA := fun z a b ↦ (Q.smooth (P.chart i) z a b).mono (hu.trans inter_subset_left)
  refine (scaled_energy hD hA ht hσ).congr' ?_
  filter_upwards [hs] with t hs'
  rw [he K hk hK _ _ hs'.1]
  apply congrArg ((starRingEnd ℂ) (σ t) * ·)
  have hv : C.coordinateValue (Q.map (s t)) (P.chart i) =
      fun y a ↦ operatorFamily (Q.coefficients (P.chart i)) ψ a t y :=
    funext fun y ↦ funext fun a ↦ congrFun (hs'.2 a) y
  unfold energyTest frameComponent
  rw [hv]
  rfl

end ANNS.SmoothBundle.CoordinateCover
