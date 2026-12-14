module

public import ANNS.ChapterI.GreeneAnnihilator

/-! # On any compact set a nonnegative smooth test has Laplacian at least one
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
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,Chart n) ∞ (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]
variable [SigmaCompactSpace M] [T2Space M]
    [IsContinuousRiemannianBundle (Chart n) (fun p : M ↦ TangentSpace 𝓘(ℝ,Chart n) p)]


variable (n) in
def lapRange (K : Set M) : Submodule ℝ C(K,ℝ) where
  carrier := {g | ∃ f,Test n univ f ∧ traceOn K (lap n f) = g}
  zero_mem' := ⟨fun _ ↦ 0,⟨contMDiff_const,HasCompactSupport.zero,subset_univ _⟩,
    by rw [lap_const,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,by rw [lap_add hf.smooth hg.smooth,map_add]⟩
  smul_mem' := by
    rintro r _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.smul r,by rw [lap_smul r hf.smooth,map_smul]⟩

variable [PreconnectedSpace M] [NoncompactSpace M]

variable (n) in
theorem trace_mem (hk : IsCompact K) (hf : Test n univ f) :
    traceOn K f ∈ (lapRange n K).topologicalClosure := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  by_contra h
  obtain ⟨F,hF,hN⟩ := separates_closure _ h
  exact hN (annihilator hk F (fun g hg ↦ hF _ ⟨g,hg,rfl⟩) hf)

variable (n) in
theorem positive_lap (hk : IsCompact K) :
    ∃ w,Test n univ w ∧ ∀ p ∈ K,1 ≤ lap n w p := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  obtain ⟨b,hb,he⟩ := extend (n := n) hk isOpen_univ (subset_univ _)
    (contMDiffOn_const (c := (2:ℝ)))
  have hc : traceOn K b ∈ closure (lapRange n K : Set C(K,ℝ)) := trace_mem n hk hb
  obtain ⟨_,⟨w,hw,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hc 1 one_pos
  refine ⟨w,hw,fun p hp ↦ ?_⟩
  have hu := (ContinuousMap.dist_apply_le_dist (⟨p,hp⟩ : K)).trans_lt hd
  rw [traceOn_apply K hb.smooth.continuous,traceOn_apply K hw.laplacian.smooth.continuous,
    Real.dist_eq] at hu
  change |b p - lap n w p| < 1 at hu
  rw [(he p hp).eq_of_nhds] at hu
  linarith [(abs_lt.mp hu).2]

variable (n) in
theorem barrier (hk : IsCompact K) :
    ∃ w,Test n univ w ∧ (∀ p,0 ≤ w p) ∧ ∀ p ∈ K,1 ≤ lap n w p := by
  obtain ⟨v,hv,h1⟩ := positive_lap n hk
  obtain ⟨b,hb,he,hp⟩ := cutoff n (hk.union hv.compact) isOpen_univ (subset_univ _)
  obtain ⟨r,hr⟩ := IsCompact.exists_bound_of_continuousOn hv.compact hv.smooth.continuous.continuousOn
  refine ⟨_,hv.add (hb.smul |r|),fun p ↦ ?_,fun p h ↦ ?_⟩
  · rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases h : p ∈ tsupport v
    · rw [(he p (Or.inr h)).eq_of_nhds,mul_one]
      have hx := hr p h
      rw [Real.norm_eq_abs] at hx
      linarith [(abs_le.mp hx).1,le_abs_self r]
    · rw [image_eq_zero_of_notMem_tsupport h,zero_add]
      exact mul_nonneg (abs_nonneg _) (hp p).1
  · rw [lap_add hv.smooth (hb.smul |r|).smooth,lap_smul _ hb.smooth,Pi.add_apply,
      Pi.smul_apply,lap_congr n (he p (Or.inl h)),lap_const,Pi.zero_apply,smul_zero,add_zero]
    exact h1 p h


end Beltrami

end ANNS.GreeneWu
