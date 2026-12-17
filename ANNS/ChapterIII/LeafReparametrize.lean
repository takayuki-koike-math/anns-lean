module

public import ANNS.ChapterIII.LeafVelocity
public import ANNS.ChapterIII.UnderlyingSmooth

/-! # ANNS III.2.10. Independence of the real coordinates of a leaf -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {M : Set (H n)} {f g : E → H n}

theorem HorizontalAt.congr (hf : HorizontalAt M f u) (he : f =ᶠ[𝓝 u] g) :
    HorizontalAt M g u := by
  refine ⟨hf.smooth.congr_of_eventuallyEq he.symm,by rw [← he.fderiv_eq]; exact hf.immersion,?_⟩
  rw [← he.eq_of_nhds,← he.fderiv_eq]
  exact hf.tangency

theorem HorizontalAt.reparam {r : E → E} (hf : HorizontalAt M f (r u))
    (hc : ContDiffAt ℝ ∞ r u) (hi : Bijective (fderiv ℝ r u)) :
    HorizontalAt M (f ∘ r) u := by
  have he := fderiv_comp u hf.diff (hc.differentiableAt (by simp))
  refine ⟨hf.smooth.comp u hc,by rw [he]; exact hf.immersion.comp hi.1,?_⟩
  obtain ⟨ρ,hr,ht⟩ := hf.tangency
  refine ⟨ρ,hr,fun v ↦ (ht v).trans ?_⟩
  rw [he]
  constructor
  · rintro ⟨w,rfl⟩
    obtain ⟨z,rfl⟩ := hi.2 w
    exact ⟨z,rfl⟩
  · rintro ⟨w,rfl⟩
    exact ⟨_,rfl⟩

theorem smooth_change [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L] (p q : L)
    (hu : u ∈ ((chartAt E p).symm.trans (chartAt E q)).source) :
    ContDiffAt ℝ ∞ ((chartAt E p).symm.trans (chartAt E q)) u := by
  have ha := (𝓘(ℝ,E)).contDiffWithinAt_extendCoordChange
    (IsManifold.chart_mem_maximalAtlas (n := ∞) p)
    (IsManifold.chart_mem_maximalAtlas q) (x := u) (by
      rw [ModelWithCorners.extendCoordChange_source]
      exact ⟨u,hu,rfl⟩)
  rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ] at ha
  exact ha

theorem real_change [ChartedSpace E L] [IsManifold 𝓘(ℝ,E) ∞ L] (p q : L)
    (hu : u ∈ ((chartAt E p).symm.trans (chartAt E q)).source) :
    Bijective (fderiv ℝ ((chartAt E p).symm.trans (chartAt E q)) u) := by
  let r := (chartAt E p).symm.trans (chartAt E q)
  have hf : DifferentiableAt ℝ r u := (smooth_change p q hu).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ r.symm (r u) :=
    (smooth_change q p (r.map_source hu)).differentiableAt (by simp)
  have ht : r.symm ∘ r =ᶠ[𝓝 u] id :=
    (r.open_source.eventually_mem hu).mono fun _ hx ↦ r.left_inv hx
  have hd := (hg.hasFDerivAt.comp u hf.hasFDerivAt).fderiv
  rw [ht.fderiv_eq,fderiv_id] at hd
  have hi : Injective (fderiv ℝ r u) :=
    (show LeftInverse (fderiv ℝ r.symm (r u)) (fderiv ℝ r u) from
      fun v ↦ DFunLike.congr_fun hd.symm v).injective
  have hs : r ∘ r.symm =ᶠ[𝓝 (r u)] id :=
    (r.open_target.eventually_mem (r.map_source hu)).mono fun _ hx ↦ r.right_inv hx
  have hf' : DifferentiableAt ℝ r (r.symm (r u)) := by rw [r.left_inv hu]; exact hf
  have he := (hf'.hasFDerivAt.comp (r u) hg.hasFDerivAt).fderiv
  rw [hs.fderiv_eq,fderiv_id,r.left_inv hu] at he
  exact ⟨hi,fun v ↦ ⟨_,DFunLike.congr_fun he.symm v⟩⟩

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
