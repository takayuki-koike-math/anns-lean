module

public import ANNS.ChapterI.SobolevRellich
public import ANNS.ChapterI.SmoothEllipticDecomposition

/-! # ANNS I.8.30–31 — propagation of regularity and comparison of kernels

It is enough to establish smooth regularity at exponent zero. Naturality
and injectivity of the order maps transfer it to every higher exponent.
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

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)


theorem differential_regular_all (hr : C.SobolevSmoothRegularity P Q) (k : ℕ)
    (u : C.SobolevSpace P (k+m)) (f : C.compatible)
    (hu : C.differentialSobolev P Q k u = C.sobolevInclusion P k f) :
    ∃ g : C.compatible, C.sobolevInclusion P (k+m) g = u ∧ Q.map g = f := by
  let h := Nat.add_le_add_right (Nat.zero_le k) m
  have he : C.differentialSobolev P Q 0 (C.sobolevLower P h u) = C.sobolevInclusion P 0 f := by
    rw [← ContinuousLinearMap.comp_apply,← C.differentialSobolev_lower P Q (Nat.zero_le k),
      ContinuousLinearMap.comp_apply,hu,sobolevLower_inclusion]
  obtain ⟨g,hg,hQ⟩ := hr _ _ he
  refine ⟨g,C.sobolevLower_injective P h ?_,hQ⟩
  rw [sobolevLower_inclusion,hg]

def smoothToDifferentialKernel (k : ℕ) : Q.map.ker →ₗ[ℂ] (C.differentialSobolev P Q k).ker :=
  ((C.sobolevInclusion P (k+m)).comp Q.map.ker.subtype).codRestrict _ (by
    intro g
    change C.differentialSobolev P Q k (C.sobolevInclusion P (k+m) g.val) = 0
    rw [differentialSobolev_inclusion,show Q.map g.val=0 from g.property,map_zero])

theorem smoothToDifferentialKernel_injective (k : ℕ) :
    Injective (C.smoothToDifferentialKernel P Q k) := by
  intro f g h
  exact Subtype.ext (C.sobolevInclusion_injective P (k+m) (congrArg Subtype.val h))

def smoothKernelEquivAt (hr : C.SobolevSmoothRegularity P Q) (k : ℕ) :
    Q.map.ker ≃ₗ[ℂ] (C.differentialSobolev P Q k).ker :=
  LinearEquiv.ofBijective (C.smoothToDifferentialKernel P Q k)
    ⟨C.smoothToDifferentialKernel_injective P Q k,by
      intro u
      have h : C.differentialSobolev P Q k u.val = C.sobolevInclusion P k 0 := by
        rw [map_zero]; exact u.property
      obtain ⟨g,hg,hQ⟩ := C.differential_regular_all P Q hr k _ _ h
      exact ⟨⟨g,hQ⟩,Subtype.ext hg⟩⟩

theorem differentialRealization_kernel_eq (hr : C.SobolevSmoothRegularity P Q) (k : ℕ) :
    (C.differentialRealization P Q k).ker = Q.map.ker.map (C.sobolevInclusion P k) := by
  unfold differentialRealization
  rw [EllipticEstimate.realization_kernel _ _ (C.sobolevLower_injective P _)]
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have h : C.differentialSobolev P Q k u = C.sobolevInclusion P k 0 := by
      rw [map_zero]; exact hu
    obtain ⟨g,hg,hQ⟩ := C.differential_regular_all P Q hr k _ _ h
    refine ⟨g,hQ,?_⟩
    subst u
    exact (C.sobolevLower_inclusion P (Nat.le_add_right k m) g).symm
  · rintro ⟨g,hg,rfl⟩
    exact ⟨C.sobolevInclusion P (k+m) g,(C.smoothToDifferentialKernel P Q k ⟨g,hg⟩).property,
      C.sobolevLower_inclusion P (Nat.le_add_right k m) g⟩

end ANNS.SmoothBundle.CoordinateCover
