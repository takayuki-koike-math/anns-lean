module

public import ANNS.ChapterI.EllipticBundleDifferences
public import ANNS.ChapterI.EllipticSmoothReconstruction
public import ANNS.ChapterI.EllipticBundleConsequences

/-! # ANNS I.8.30–31 — elliptic regularity and the common finite-dimensional kernel

Use rapid smooth approximation and iterated difference quotients on interior windows. The estimates and reconstruction work on the given bundle at every nonnegative integral Sobolev exponent.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [CompactSpace M]

theorem elliptic_smoothRegularity (hm : 0 < m) (h : C.IsElliptic Q) :
    C.SobolevSmoothRegularity P Q := by
  intro u f hu
  obtain ⟨s,hs,hr⟩ := dense_rapid_approximation (C.sobolevInclusion_dense P (0+m))
    (C.differentialSobolev P Q 0).continuous u
  have hres : C.RapidEquation P Q s f := by
    intro p
    simpa only [map_smul,map_sub,differentialSobolev_inclusion,hu] using hr p
  obtain ⟨R,hR⟩ := C.elliptic_partition_open P Q hm h
  have hc (i : R.Index) (a : Fin r) :
      ControlledDifferences (fun t ↦ C.sobolevCoordinate R (s t) i a) := by
    obtain ⟨j,he,hj,W,ho,hk,D,_,hw⟩ := hR i
    rw [he] at hw
    have hs' := C.carrier_in_window P R i j he hj
    exact C.bundle_controlled_differences P R Q hm hs hres i j he
      (ho.inter (C.weightWindow_open P j)) (subset_inter hk hs') inter_subset_right
      (fun K hl _ ↦ ⟨D,hw _ (hl.trans inter_subset_left)⟩) a
  obtain ⟨g,hg⟩ := C.smooth_of_refined_differences P R hs hc
  refine ⟨g,hg,(C.sobolevInclusion_injective P 0) ?_⟩
  rw [← C.differentialSobolev_inclusion P Q 0,hg,hu]

theorem elliptic_regular_all (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ)
    (u : C.SobolevSpace P (k+m)) (f : C.compatible)
    (hu : C.differentialSobolev P Q k u = C.sobolevInclusion P k f) :
    ∃ g : C.compatible,C.sobolevInclusion P (k+m) g = u ∧ Q.map g = f :=
  C.differential_regular_all P Q (C.elliptic_smoothRegularity P Q hm h) k u f hu

/-- ANNS I.8.30 in the domain formulation. -/
theorem elliptic_regular (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ)
    (v : (C.differentialRealization P Q k).domain) (f : C.compatible)
    (he : C.differentialRealization P Q k v = C.sobolevInclusion P k f) :
    ∃ g : C.compatible,C.sobolevInclusion P k g = v.val ∧ Q.map g = f := by
  have hg : (v.val,C.differentialRealization P Q k v) ∈
      (C.differentialRealization P Q k).graph := (C.differentialRealization P Q k).mem_graph v
  rw [C.differentialRealization_graph] at hg
  obtain ⟨u,hu⟩ := hg
  have h₁ : C.sobolevLower P (Nat.le_add_right k m) u = v.val := congrArg Prod.fst hu
  have h₂ : C.differentialSobolev P Q k u = C.differentialRealization P Q k v := congrArg Prod.snd hu
  obtain ⟨g,hg,hf⟩ := C.elliptic_regular_all P Q hm h k u f (h₂.trans he)
  exact ⟨g,by rw [← h₁,← hg,C.sobolevLower_inclusion],hf⟩

/-- ANNS I.8.31, identification of the kernel at every Sobolev exponent. -/
theorem elliptic_kernel_eq (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    (C.differentialRealization P Q k).ker = Q.map.ker.map (C.sobolevInclusion P k) :=
  C.differentialRealization_kernel_eq P Q (C.elliptic_smoothRegularity P Q hm h) k

def ellipticKernelEquiv (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    Q.map.ker ≃ₗ[ℂ] (C.differentialSobolev P Q k).ker :=
  C.smoothKernelEquivAt P Q (C.elliptic_smoothRegularity P Q hm h) k

end ANNS.SmoothBundle.CoordinateCover
