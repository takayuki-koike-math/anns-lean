module

public import ANNS.ChapterI.GreeneImmersion
public import ANNS.ChapterI.TubularNeighborhood
public import ANNS.ChapterIII.UnderlyingSmooth
public import ANNS.ChapterIII.DolbeaultTrivialH
public import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-! # A smooth Euclidean neighborhood retraction for a compact pure atlas

The retraction comes from the tubular neighborhood theorem for smooth
embeddings. No orthogonality of the fibers is asserted.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter Topology
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Dolbeault.ScalarForms

variable {M : TopCat.{0}} {A : Atlas M} {n : ℕ}

/-- A smooth embedding and a smooth retraction on an open neighborhood of its image. -/
structure SmoothRetract (b : A.Pure n) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  emb : M → E
  ret : E → M
  domain : Set E
  isOpen : IsOpen domain
  mem : ∀ x, emb x ∈ domain
  left : LeftInverse ret emb
  smooth_emb : letI := b.charted
    Manifold.IsSmoothEmbedding 𝓘(ℝ,H n) 𝓘(ℝ,E) ∞ emb
  smooth_ret : letI := b.charted
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H n) ∞ ret domain

namespace SmoothRetract

section Embedding

variable {D E X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace D X]
  [IsManifold 𝓘(ℝ,D) ∞ X]

/-- Pass from Whitney's injective tangent map to the local normal form
required by the tubular neighborhood theorem. -/
theorem of_injective_mfderiv {f : X → E} (hf : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f)
    (ht : IsEmbedding f) (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f x)) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ f := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := GreeneWu.Extra D E) ?_,ht⟩
  intro x
  refine GreeneWu.immersion_at f x
    (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm))
    (mem_chart_source D x) ?_
  let e := tangentSpaceCastModel 𝓘(ℝ,D) x
  let d := tangentSpaceCastModel 𝓘(ℝ,E) (f x)
  have htangent (v : TangentSpace 𝓘(ℝ,D) x) :
      d (mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f x v) =
        fderiv ℝ (f ∘ (chartAt D x).symm) (chartAt D x x) (e v) := by
    rw [mfderiv,ite_eq_left (hf.mdifferentiable (by simp) x),modelWithCornersSelf_coe,
      range_id,fderivWithin_univ]
    rfl
  intro v w he
  obtain ⟨v,rfl⟩ := e.surjective v
  obtain ⟨w,rfl⟩ := e.surjective w
  rw [← htangent v,← htangent w] at he
  exact congrArg e (hi x (d.injective he))

end Embedding

/-- No dimension bound on the ambient Euclidean space is needed. -/
theorem exists_euclidean [T2Space M] [CompactSpace M] [Nonempty M] (b : A.Pure n) :
    ∃ N : ℕ, Nonempty (SmoothRetract b (EuclideanSpace ℝ (Fin N))) := by
  let := b.charted
  let := b.real ∞
  obtain ⟨N,f,hf,he,hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ,H n)) (M := M)
  have h := of_injective_mfderiv hf he.isEmbedding hi
  obtain ⟨U,r,hu,hr,hl⟩ := NormalTube.smooth_retraction h (Classical.arbitrary M)
  exact ⟨N,⟨f,r,U,U.isOpen,hu,hl,h,hr⟩⟩

variable {b : A.Pure n} {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (R : SmoothRetract b E)

theorem continuous_emb : Continuous R.emb := by
  let := b.charted
  let := b.real ∞
  exact R.smooth_emb.contMDiff.continuous

theorem continuousOn_ret : ContinuousOn R.ret R.domain := by
  let := b.charted
  exact R.smooth_ret.continuousOn

theorem injective_emb : Injective R.emb := R.left.injective

theorem ret_comp_emb : R.ret ∘ R.emb = id := funext R.left

variable (a : (line A).Display)

theorem isOpen_chart : IsOpen (R.domain ∩ R.ret ⁻¹' (a.base : Set M)) :=
  R.continuousOn_ret.isOpen_inter_preimage R.isOpen a.base.isOpen

theorem emb_chart : ContDiffOn ℝ ∞ (R.emb ∘ a.e.symm) a.domain := by
  intro z hz
  have hn : n = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source (a.from_domain hz)))
  subst n
  let := b.charted
  let := b.real ∞
  have ha : a.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H a.dim) ∞ M :=
    IsManifold.subset_maximalAtlas (b.mem_atlas.mpr a.admitted)
  exact (contMDiffOn_iff_contDiffOn.mp (R.smooth_emb.contMDiff.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas ha)))
    z hz.1 |>.mono (show (a.domain : Set (H a.dim)) ⊆ a.e.target from fun _ hy => hy.1)

theorem chart_ret :
    ContDiffOn ℝ ∞ (a.e ∘ R.ret) (R.domain ∩ R.ret ⁻¹' (a.base : Set M)) := by
  intro z hz
  have hn : n = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source hz.2))
  subst n
  let := b.charted
  let := b.real ∞
  have ha : a.e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H a.dim) ∞ M :=
    IsManifold.subset_maximalAtlas (b.mem_atlas.mpr a.admitted)
  exact (contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas ha).comp
    (R.smooth_ret.mono inter_subset_left) (fun _ hy => a.source hy.2))) z hz

end SmoothRetract
end ANNS.ChapterIII.IntersectionCup
