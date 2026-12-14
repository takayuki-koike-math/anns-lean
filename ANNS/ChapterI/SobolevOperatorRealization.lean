module

public import ANNS.ChapterI.DifferentialSobolevExtension
public import ANNS.ChapterI.SobolevWeakJets
public import ANNS.ChapterI.EllipticEstimateCore

/-! # The actual Sobolev realization and the consequence of an elliptic estimate

The domain is exactly the range of the proved injective Sobolev inclusion.
It is dense without any ellipticity hypothesis. A stated estimate on smooth
sections extends by density and implies closedness of this actual graph.
The geometric estimate I.8.29 itself is not an axiom of this module.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Bundle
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

def differentialRealization (k : ℕ) : Operator.Map (C.SobolevSpace P k) (C.SobolevSpace P k) :=
  EllipticEstimate.realization (C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m)) (C.differentialSobolev P Q k)

theorem differentialRealization_graph (k : ℕ) :
    (C.differentialRealization P Q k).graph=
      ((C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m)).prod (C.differentialSobolev P Q k)).range :=
  EllipticEstimate.realization_graph _ _ (C.sobolevLower_injective P _)

theorem differentialRealization_domain (k : ℕ) (u : C.SobolevSpace P k) :
    u ∈ (C.differentialRealization P Q k).domain ↔
      u ∈ range (C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m)) := by
  rw [LinearPMap.mem_domain_iff,C.differentialRealization_graph P Q k]
  constructor
  · rintro ⟨v,s,hs⟩
    exact ⟨s,congrArg Prod.fst hs⟩
  · rintro ⟨s,rfl⟩
    exact ⟨C.differentialSobolev P Q k s,s,rfl⟩

theorem differentialRealization_dense (k : ℕ) :
    Dense ((C.differentialRealization P Q k).domain : Set (C.SobolevSpace P k)) := by
  have he : ((C.differentialRealization P Q k).domain : Set (C.SobolevSpace P k))=
      range (C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m)) :=
    Set.ext (C.differentialRealization_domain P Q k)
  rw [he]
  exact C.sobolevLower_dense P _

theorem differentialRealization_smooth_graph (k : ℕ) (f : C.compatible) :
    (C.sobolevInclusion P k f,C.sobolevInclusion P k (Q.map f)) ∈
      (C.differentialRealization P Q k).graph := by
  rw [C.differentialRealization_graph P Q k]
  refine ⟨C.sobolevInclusion P (k+m) f,?_⟩
  exact Prod.ext (C.sobolevLower_inclusion P _ f) (C.differentialSobolev_inclusion P Q k f)

theorem differentialEstimate_extend (k : ℕ) {c : ℝ}
    (hest : ∀ f : C.compatible,‖C.sobolevInclusion P (k+m) f‖ ≤
      c*(‖C.sobolevInclusion P k (Q.map f)‖+‖C.sobolevInclusion P k f‖)) :
    EllipticEstimate.Estimate (C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m))
      (C.differentialSobolev P Q k) c := by
  intro u
  refine (C.sobolevInclusion_dense P (k+m)).induction ?_ (isClosed_le (by fun_prop) (by fun_prop)) u
  rintro _ ⟨f,rfl⟩
  rw [C.differentialSobolev_inclusion P Q k,C.sobolevLower_inclusion]
  exact hest f

theorem differentialRealization_closed_of_estimate (k : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hest : ∀ f : C.compatible,‖C.sobolevInclusion P (k+m) f‖ ≤
      c*(‖C.sobolevInclusion P k (Q.map f)‖+‖C.sobolevInclusion P k f‖)) :
    (C.differentialRealization P Q k).IsClosed :=
  EllipticEstimate.realization_closed _ _ (C.sobolevLower_injective P _) hc
    (C.differentialEstimate_extend P Q k hest)

theorem differentialKernel_finite_of_compact_estimate (k : ℕ)
    (hcompact : IsCompactOperator (C.sobolevLower P (k := k) (l := k+m) (Nat.le_add_right k m)))
    {c : ℝ} (hc : 0 ≤ c)
    (hest : ∀ f : C.compatible,‖C.sobolevInclusion P (k+m) f‖ ≤
      c*(‖C.sobolevInclusion P k (Q.map f)‖+‖C.sobolevInclusion P k f‖)) :
    FiniteDimensional ℂ (C.differentialSobolev P Q k).ker :=
  EllipticEstimate.finiteDimensional_kernel _ _ hcompact hc (C.differentialEstimate_extend P Q k hest)

end ANNS.SmoothBundle.CoordinateCover
