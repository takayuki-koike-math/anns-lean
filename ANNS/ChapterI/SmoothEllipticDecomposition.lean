module

public import ANNS.ChapterI.SmoothEllipticRange
public import ANNS.ChapterI.SelfAdjointDecomposition

/-! # I.8.31–32 transferred to the original smooth-section spaces

The completed and smooth kernels are identified by the actual inclusion.
Compact inclusion, an elliptic estimate, smooth regularity, and equality
with the actual unbounded adjoint imply the native smooth orthogonal
decomposition. These analytic premises are explicit, not new axioms or
claims that the general geometric analytic theorems have already been proved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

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

def differentialSmooth_kernelMap : Q.map.ker →ₗ[ℂ] (C.differentialSobolev P Q 0).ker :=
  ((C.sobolevInclusion P (0+m)).comp Q.map.ker.subtype).codRestrict _ (by
    intro g
    change C.differentialSobolev P Q 0 (C.sobolevInclusion P (0+m) g.val)=0
    rw [C.differentialSobolev_inclusion,show Q.map g.val=0 from g.property,map_zero])

def differentialSmooth_kernelEquiv (hreg : C.SobolevSmoothRegularity P Q) :
    Q.map.ker ≃ₗ[ℂ] (C.differentialSobolev P Q 0).ker :=
  LinearEquiv.ofBijective (C.differentialSmooth_kernelMap P Q) ⟨by
    intro f g h
    apply Subtype.ext
    exact C.sobolevInclusion_injective P (0+m) (congrArg Subtype.val h),by
    intro u
    obtain ⟨g,hg⟩ := C.differentialSmooth_kernel_lift P Q hreg u
    exact ⟨g,Subtype.ext hg⟩⟩

theorem differentialSmooth_kernel_finite
    (hreg : C.SobolevSmoothRegularity P Q)
    (hcompact : IsCompactOperator (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _)))
    {c : ℝ} (hc : 0 ≤ c)
    (hest : EllipticEstimate.Estimate (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _))
      (C.differentialSobolev P Q 0) c) : FiniteDimensional ℂ Q.map.ker := by
  let : FiniteDimensional ℂ (C.differentialSobolev P Q 0).ker :=
    EllipticEstimate.finiteDimensional_kernel _ _ hcompact hc hest
  exact (C.differentialSmooth_kernelEquiv P Q hreg).symm.finiteDimensional

theorem differentialSmooth_decomposition
    (hreg : C.SobolevSmoothRegularity P Q)
    (hcompact : IsCompactOperator (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _)))
    {c : ℝ} (hc : 0 ≤ c)
    (hest : EllipticEstimate.Estimate (C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _))
      (C.differentialSobolev P Q 0) c)
    (hs : (C.differentialRealization P Q 0).adjoint=C.differentialRealization P Q 0)
    (s : C.compatible) :
    ∃ a b : C.compatible,a ∈ Q.map.ker ∧ b ∈ Q.map.range ∧ a+b=s ∧
      inner ℂ (C.sobolevInclusion P 0 a) (C.sobolevInclusion P 0 b)=0 := by
  let j := C.sobolevLower P (k := 0) (l := 0+m) (Nat.zero_le _)
  let D := C.differentialSobolev P Q 0
  let T := C.differentialRealization P Q 0
  have hd : Dense (T.domain : Set (C.SobolevSpace P 0)) := C.differentialRealization_dense P Q 0
  obtain ⟨k,hk,r,hr,hkr⟩ := EllipticEstimate.selfAdjoint_decomposition j D
    (C.sobolevLower_injective P _) hcompact hc hest hd hs (C.sobolevInclusion P 0 s)
  obtain ⟨u,hu,huk⟩ := hk
  change D u=0 at hu
  change j u=k at huk
  have hu0 : D u=C.sobolevInclusion P 0 0 := by rw [map_zero]; exact hu
  obtain ⟨a,ha,hQa⟩ := hreg u 0 hu0
  have hak : C.sobolevInclusion P 0 a=k := by
    rw [← huk,← ha]
    exact (C.sobolevLower_inclusion P (Nat.zero_le (0+m)) a).symm
  have hbr : C.sobolevInclusion P 0 (s-a)=r := by
    rw [map_sub,hak,← hkr]
    abel
  obtain ⟨v,hv⟩ := hr
  have hvb : D v=C.sobolevInclusion P 0 (s-a) := hv.trans hbr.symm
  obtain ⟨b,_,hQb⟩ := hreg v (s-a) hvb
  refine ⟨a,s-a,hQa,⟨b,hQb⟩,by abel,?_⟩
  rw [hak,hbr]
  have hkT : k ∈ T.ker := by
    rw [show T=EllipticEstimate.realization j D from rfl,
      EllipticEstimate.realization_kernel j D (C.sobolevLower_injective P _)]
    exact ⟨u,hu,huk⟩
  have hrT : r ∈ T.toFun.range := by
    rw [show T=EllipticEstimate.realization j D from rfl,
      EllipticEstimate.realization_range j D (C.sobolevLower_injective P _)]
    exact ⟨v,hv⟩
  have hkorth : k ∈ T.toFun.rangeᗮ := by
    rw [← Operator.ker_adjoint T hd,show T.adjoint=T from hs]
    exact hkT
  exact (T.toFun.range.mem_orthogonal' k).mp hkorth r hrT

end ANNS.SmoothBundle.CoordinateCover
