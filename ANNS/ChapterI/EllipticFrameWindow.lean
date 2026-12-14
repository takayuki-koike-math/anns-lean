module

public import ANNS.ChapterI.EllipticFrameResidual
public import ANNS.ChapterI.EllipticBundleResidual
public import ANNS.ChapterI.EllipticSquareRefinement
public import ANNS.ChapterI.EllipticWeakWeights

/-! # Interior estimates on the orthogonal complement of the smooth image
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

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]

theorem frame_weak_window (hm : 0 < m) (h : C.IsElliptic Q) (hF : C.HasFrameFormula P e)
    {s : ℕ → C.compatible} {u : C.SobolevSpace P 0}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P 0 (s t)) atTop (𝓝 u))
    (hr : ∀ p : ℕ,Tendsto (fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) •
      (e (C.sobolevInclusion P 0 (s t)) - e u)) atTop (𝓝 0))
    (hy : ∀ g : C.compatible,inner ℂ (e u) (e (C.sobolevInclusion P 0 (Q.map g))) = 0)
    (i : P.Index) (x : C.weightWindow P i) :
    ∃ W : Set (Chart n),IsOpen W ∧ x.val ∈ W ∧
      ∀ c : Chart n → ℂ,ContDiff ℝ ∞ c → HasCompactSupport c → tsupport c ⊆ W →
        ∀ a,ControlledDifferences (fun t y ↦ c y * C.coordinateValue (s t) (P.chart i) y a) := by
  obtain ⟨U,hU,hx,hu,D,hD,he⟩ := hF i x x.property
  have hA := fun z a b ↦ (Q.smooth (P.chart i) z a b).mono (hu.trans inter_subset_left)
  have hw := C.frame_weak_residual P Q e i hU hu hD he hr hy
  let F := fun a t y ↦ C.coordinateValue (s t) (P.chart i) y a
  have hf (σ : ℕ → ℂ) (hσ : Tendsto σ atTop (𝓝 0)) (b : Fin r) :
      LocallyNull U (scaled σ (F b)) := by
    have ht : LocallyNull U (fun t y ↦ C.coordinateValue (σ t • s t) (P.chart i) y b) :=
      fun K hk hK ↦ (C.local_scaled_sequence P hs hσ i b hu K hk hK).value
    refine ht.congr ?_
    intro t y hy'
    have h₁ : y ∈ (C.chart (P.chart i)).target := (hu hy').1
    simp only [F,scaled,← C.coordinateEvaluation_apply _ _ h₁,map_smul,Pi.smul_apply,smul_eq_mul]
  obtain ⟨W,ho,hx',_,hW⟩ := weak_weighted_window hU hx hm
    (C.ellipticAt_chart Q h (P.chart i) (hu hx).1) hA hD
    (fun a t ↦ ((s t).val (P.chart i) a).property.1.mono (hu.trans inter_subset_left)) hf hw
  exact ⟨W,ho,hx',hW⟩

end ANNS.SmoothBundle.CoordinateCover
