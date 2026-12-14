module

public import ANNS.ChapterI.NativeOpenPrimalGluing
public import ANNS.ChapterI.ManifoldOpenPartitions

/-! # I.8.53: actual Mayer-Vietoris exactness for nontrivial bundles

Mathlib constructs a subordinate partition on the open union. Its locally
vanishing weights extend the overlap form smoothly into each member. Thus
surjectivity is proved for the actual difference of restrictions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

theorem weighted_coordinate (a : M → ℂ) (α : Section (E := E) (B := B) p)
    (j : A.Index) (y : E) :
    coordinate A (fun x ↦ a x • α x) j y=a ((A.chart j).symm y) • coordinate A α j y := by
  rw [coordinate_congr_at A (fun x ↦ a x • α x) (a ((A.chart j).symm y) • α) j y rfl]
  exact congrFun ((coordinateLM A j).map_smul (a ((A.chart j).symm y)) α) y

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B]
  [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] in
theorem scalar_coordinate_smooth (U : Opens M) (a : M → ℂ)
    (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a U) (j : A.Index) :
    ContDiffOn ℝ ∞ (fun y ↦ a ((A.chart j).symm y)) (domain A U j) :=
  contMDiffOn_iff_contDiffOn.mp (ha.comp
    ((contMDiffOn_symm_of_mem_maximalAtlas (A.modelCover.chart_smooth j)).mono (fun _ hy ↦ hy.1))
    (fun _ hy ↦ hy.2))

theorem smoothOn_weighted (U V : Opens M) (α : Section (E := E) (B := B) p)
    (hα : SmoothOn A (U ⊓ V) α) (a : M → ℂ)
    (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ a (U ⊔ V))
    (hzero : ∀ x ∈ U,x ∉ V → a=ᶠ[𝓝 x] 0) : SmoothOn A U (fun x ↦ a x • α x) := by
  intro j
  have heq : coordinate A (fun x ↦ a x • α x) j=
      (fun y ↦ a ((A.chart j).symm y) • coordinate A α j y) :=
    funext (weighted_coordinate A a α j)
  rw [heq]
  intro y hy
  by_cases hV : (A.chart j).symm y ∈ V
  · exact (((scalar_coordinate_smooth A (U ⊔ V) a ha j).contDiffAt
      ((domain A (U ⊔ V) j).isOpen.mem_nhds ⟨hy.1,Or.inl hy.2⟩)).smul
      ((hα j).contDiffAt ((domain A (U ⊓ V) j).isOpen.mem_nhds ⟨hy.1,hy.2,hV⟩))).contDiffWithinAt
  · have hz := (hzero _ hy.2 hV).comp_tendsto
      ((A.chart j).continuousOn_symm.continuousAt ((A.chart j).open_target.mem_nhds hy.1))
    have H : (fun z ↦ a ((A.chart j).symm z) • coordinate A α j z)=ᶠ[𝓝 y]
        (fun _ ↦ (0 : E [⋀^Fin p]→L[ℝ] (Fin r → ℂ))) := by
      filter_upwards [hz] with z hz
      change a ((A.chart j).symm z)=0 at hz
      rw [hz,zero_smul]
    exact (contDiffAt_const.congr_of_eventuallyEq H).contDiffWithinAt

variable [T2Space M] [SigmaCompactSpace M]

theorem difference_surjective (U V : Opens M) (p : ℕ) : Surjective (difference A U V p) := by
  intro α
  obtain ⟨ρ,σ,hρ,hσ,h1,hρ0,hσ0⟩ := ManifoldOpenPartitions.two_partition (E := E) U V
  let a : Space A U p := pack A U (fun x ↦ (σ x : ℂ) • α.val x)
    (smoothOn_weighted A U V α.val α.property.1 (fun x ↦ (σ x : ℂ))
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hσ) (by
        intro x hx hn
        filter_upwards [hσ0 x (Or.inl hx) hn] with y hy
        change σ y=0 at hy
        simp only [hy,Complex.ofReal_zero,Pi.zero_apply]))
  have hα : SmoothOn A (V ⊓ U) α.val := by
    simpa only [inf_comm] using α.property.1
  have hρ' : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ) ∞ ρ (V ⊔ U) := by simpa only [sup_comm] using hρ
  let b : Space A V p := pack A V (fun x ↦ (ρ x : ℂ) • α.val x)
    (smoothOn_weighted A V U α.val hα (fun x ↦ (ρ x : ℂ))
      (Complex.ofRealCLM.contMDiff.comp_contMDiffOn hρ') (by
        intro x hx hn
        filter_upwards [hρ0 x (Or.inr hx) hn] with y hy
        change ρ y=0 at hy
        simp only [hy,Complex.ofReal_zero,Pi.zero_apply]))
  refine ⟨(a,-b),?_⟩
  apply ext A
  intro x hx
  rw [difference_apply A U V _ hx]
  change a.val x- -(b.val x)=α.val x
  rw [show a.val x=(σ x : ℂ) • α.val x from pack_apply A U _ _ hx.1,
    show b.val x=(ρ x : ℂ) • α.val x from pack_apply A V _ _ hx.2,
    sub_neg_eq_add,← add_smul,← Complex.ofReal_add,add_comm (σ x),h1 x (Or.inl hx.1),
    Complex.ofReal_one,one_smul]

theorem mayerVietoris_shortExact (U V : Opens M) (p : ℕ) :
    Injective (diagonal A U V p) ∧ (diagonal A U V p).range=(difference A U V p).ker ∧
      Surjective (difference A U V p) :=
  ⟨diagonal_injective A U V p,range_diagonal A U V p,difference_surjective A U V p⟩

end ANNS.BundleConnection.Primal.Open
