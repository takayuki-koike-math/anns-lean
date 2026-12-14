module

public import ANNS.ChapterI.EllipticFrameWindow
public import ANNS.ChapterI.EllipticSmoothReconstruction

/-! # Smoothness of the weak adjoint kernel on the whole bundle

Select a single finite square partition inside the family of regularity
windows. No symmetry, parametrix or weak regularity hypothesis is used.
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

variable [CompactSpace M]

theorem frame_smooth_kernel (hm : 0 < m) (h : C.IsElliptic Q) (hF : C.HasFrameFormula P e)
    {s : ℕ → C.compatible} {u : C.SobolevSpace P 0}
    (hs : Tendsto (fun t ↦ C.sobolevInclusion P 0 (s t)) atTop (𝓝 u))
    (hr : ∀ p : ℕ,Tendsto (fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) •
      (e (C.sobolevInclusion P 0 (s t)) - e u)) atTop (𝓝 0))
    (hy : ∀ g : C.compatible,inner ℂ (e u) (e (C.sobolevInclusion P 0 (Q.map g))) = 0) :
    ∃ g : C.compatible,C.sobolevInclusion P 0 g = u := by
  classical
  let I := Σ j : P.Index,C.weightWindow P j
  choose W ho hx hw using fun z : I ↦ C.frame_weak_window P Q e hm h hF hs hr hy z.1 z.2
  let V := fun z : I ↦ (C.chart (P.chart z.1)).source ∩ (C.chart (P.chart z.1)) ⁻¹' W z
  have hv (z : I) : IsOpen (V z) := (C.chart _).isOpen_inter_preimage (ho z)
  have hc (x : M) : ∃ z : I,x ∈ V z := by
    have hne : ∃ j : P.Index, P.weight j x ≠ 0 := by
      by_contra! hz
      have hh := P.sum_sq x
      simp [hz] at hh
    obtain ⟨j,hj⟩ := hne
    have hsrc := P.subordinate j (subset_tsupport _ (show x ∈ support (P.weight j) from hj))
    have hx' : C.chart (P.chart j) x ∈ C.weightWindow P j := by
      refine ⟨(C.chart _).map_source hsrc,?_⟩
      rw [mem_preimage,(C.chart _).left_inv hsrc]
      exact hj
    let z : I := ⟨j,⟨_,hx'⟩⟩
    exact ⟨z,hsrc,hx z⟩
  obtain ⟨S⟩ := SquareSmoothPartition.exists_of_open_cover (E := Fin n → ℝ) V hv hc
  let R : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source) :=
    { Index := S.Index
      finite := S.finite
      chart := fun i ↦ P.chart (S.chart i).1
      weight := S.weight
      nonneg := S.nonneg
      compact := S.compact
      subordinate := fun i _ hy ↦ (S.subordinate i hy).1
      sum_sq := S.sum_sq }
  apply C.smooth_of_refined_differences P R hs
  intro i a
  have hsub : C.sobolevCarrier R i ⊆ W (S.chart i) := by
    rintro _ ⟨x,hx',rfl⟩
    exact (S.subordinate i hx').2
  have he : (fun t ↦ C.sobolevCoordinate R (s t) i a) =
      (fun t y ↦ C.extendedWeight R i y * C.coordinateValue (s t) (R.chart i) y a) := by
    funext t y
    simpa only [one_smul,one_mul] using (C.extendedWeight_scaled R i a (s t) 1 y).symm
  rw [he]
  exact hw (S.chart i) _ (C.extendedWeight_smooth R i) (C.extendedWeight_compact R i)
    ((C.extendedWeight_support R i).trans hsub) a

theorem elliptic_weak_kernel_smooth (hm : 0 < m) (h : C.IsElliptic Q)
    (hF : C.HasFrameFormula P e) (y : H)
    (hy : ∀ g : C.compatible, inner ℂ (e (C.sobolevInclusion P 0 (Q.map g))) y = 0) :
    ∃ f : C.compatible,e (C.sobolevInclusion P 0 f) = y := by
  obtain ⟨u,rfl⟩ := e.surjective y
  obtain ⟨s,hs,hr⟩ := dense_rapid_approximation (C.sobolevInclusion_dense P 0) e.continuous u
  obtain ⟨g,hg⟩ := C.frame_smooth_kernel P Q e hm h hF hs hr
    (fun f ↦ inner_eq_zero_symm.mp (hy f))
  exact ⟨g,congrArg e hg⟩

end ANNS.SmoothBundle.CoordinateCover
