module

public import ANNS.ChapterI.SchwartzResolvent

/-! # I.8.63. Absence of weak negative eigenvectors via a dense test inclusion. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.EuclideanGraph

open Filter Topology MeasureTheory TopologicalSpace ExteriorSymbol ExteriorDerivative
open scoped InnerProductSpace SchwartzMap Laplacian Distributions ContDiff Classical ComplexConjugate

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [r : NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]

theorem resolvent_general (f : 𝓢(E,F)) : ∃ g : 𝓢(E,F),g-Δ g=f := by
  have he : r=(NormedSpace.complexToReal : NormedSpace ℝ F) := by
    apply NormedSpace.ext
    funext a v
    change a • v=(algebraMap ℝ ℂ a) • v
    exact (IsScalarTower.algebraMap_smul ℂ a v).symm
  subst r
  exact resolvent_surjective f

variable {V H K : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem noDefect (j : V →ₗ[ℂ] H) (L : V → V) (hj : DenseRange j)
    (T : V → 𝓢(E,F)) (ht : DenseRange T)
    (J : 𝓢(E,F) →L[ℂ] K) (i : H →ₗ[ℂ] K)
    (hi : ∀ u v,⟪u,v⟫_ℂ=⟪i u,i v⟫_ℂ)
    (he : ∀ x,J (T x)=i (j x)) (hL : ∀ x,T (L x)= -(Δ (T x) : 𝓢(E,F))) :
    GraphCore.NoDefect j L := by
  intro u hu
  have hd : Continuous (fun f : 𝓢(E,F) ↦ (Δ f : 𝓢(E,F))) :=
    (LineDeriv.laplacianCLM ℝ E 𝓢(E,F)).continuous
  have ha : (fun f : 𝓢(E,F) ↦ ⟪J (f-Δ f),i u⟫_ℂ)=(fun _ ↦ 0) := by
    apply ht.equalizer ((J.continuous.comp (continuous_id.sub hd)).inner continuous_const) continuous_const
    funext x
    change ⟪J (T x-Δ (T x)),i u⟫_ℂ=0
    rw [sub_eq_add_neg,← hL,map_add,he,he,← map_add,← hi,hu]
  have hb : (fun a : H ↦ ⟪a,u⟫_ℂ)=(fun _ ↦ 0) := by
    apply hj.equalizer (continuous_id.inner continuous_const) continuous_const
    funext x
    obtain ⟨g,hg⟩ := resolvent_general (T x)
    change ⟪j x,u⟫_ℂ=0
    rw [hi,← he,← hg]
    exact congrFun ha g
  exact inner_self_eq_zero (𝕜:=ℂ) |>.mp (congrFun hb u)

theorem inclusion_dense (j : V →ₗ[ℂ] H) :
    DenseRange (j.codRestrict j.range.topologicalClosure
      (fun x ↦ Submodule.le_topologicalClosure _ ⟨x,rfl⟩)) := by
  intro x
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change x.val ∈ closure _
  apply closure_mono (s:=(j.range : Set H)) _ x.property
  rintro _ ⟨t,rfl⟩
  exact ⟨_,⟨t,rfl⟩,rfl⟩

end ANNS.EuclideanGraph
