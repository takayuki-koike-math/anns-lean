module

public import ANNS.ChapterIII.PerezContactRadius
public import ANNS.ChapterIII.PerezFilledImage

/-! # ANNS III.3.24. Closure and filling of the rotation domain. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

variable {f h : OpenPartialHomeomorph ℂ ℂ} {U K V : Set ℂ} {θ R r s : ℝ}
    {φ H G : ℂ → ℂ} {x z w : ℂ}

namespace ContactDisc

theorem image_zero (c : ContactDisc f θ U φ R) : (0:ℂ) ∈ φ '' ball 0 R :=
  ⟨0,mem_ball_self c.pos,c.zero⟩

theorem image_nontrivial (c : ContactDisc f θ U φ R) : (φ '' ball 0 R).Nontrivial := by
  apply Set.Nontrivial.image_of_injOn _ c.inj
  obtain ⟨s,hs,ht⟩ := exists_between c.pos
  refine ⟨(s:ℂ),mem_ball_zero_iff.mpr ?_,0,mem_ball_self c.pos,?_⟩
  · rwa [Complex.norm_real,Real.norm_of_nonneg hs.le]
  · exact_mod_cast hs.ne'

theorem invariant (c : ContactDisc f θ U φ R) :
    f '' (φ '' ball 0 R) = φ '' ball 0 R := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨multiplier θ * z,mem_ball_zero_iff.mpr ?_,(c.equation z hz).symm⟩
    rwa [norm_mul,multiplier_norm,one_mul,← mem_ball_zero_iff]
  rintro _ ⟨w,hw,rfl⟩
  have hz : w / multiplier θ ∈ ball (0:ℂ) R := by
    rwa [mem_ball_zero_iff,norm_div,multiplier_norm,div_one,← mem_ball_zero_iff]
  exact ⟨_,mem_image_of_mem φ hz,
    (c.equation _ hz).trans (congrArg φ (mul_div_cancel₀ _ (multiplier_ne_zero θ)))⟩

theorem compact (c : ContactDisc f θ U φ R) (a : Admissible f U) :
    IsCompact (closure (φ '' ball 0 R)) :=
  a.bounded.isCompact_closure.of_isClosed_subset isClosed_closure
    (closure_mono c.maps.image_subset)

theorem closure_invariant (c : ContactDisc f θ U φ R) (a : Admissible f U) :
    f '' closure (φ '' ball 0 R) = closure (φ '' ball 0 R) := by
  have d := f.continuousOn.mono ((closure_mono c.maps.image_subset).trans a.branches.source)
  refine Subset.antisymm (d.image_closure.trans_eq (congrArg closure c.invariant)) ?_
  apply closure_minimal _ ((c.compact a).image_of_continuousOn d).isClosed
  exact c.invariant.symm.subset.trans (image_mono subset_closure)

theorem filled (c : ContactDisc f θ U φ R) (a : Admissible f U) :
    SiegelCompactum f (fill (closure (φ '' ball 0 R))) ∧
    fill (closure (φ '' ball 0 R)) ⊆ closure U := by
  have incl := closure_mono c.maps.image_subset
  have h := c.closure_invariant a
  have hi : f.symm '' closure (φ '' ball 0 R) = closure (φ '' ball 0 R) := by
    exact (congrArg (image f.symm) h.symm).trans (by
      rw [image_image]
      exact (image_congr (fun _ hx => f.left_inv (a.branches.source (incl hx)))).trans
        (image_id _))
  obtain ⟨k,t,b,l,m,_⟩ := lemma_3_19_fill a (c.compact a)
    ((isConnected_ball c.pos).image φ c.hol.continuousOn).closure incl h hi
  exact ⟨⟨k,t,b,subset_fill (subset_closure c.image_zero),
    c.image_nontrivial.mono (subset_closure.trans subset_fill),⟨a.branches.fixed,
    l.trans a.branches.source,l.trans a.branches.target,a.branches.regular.mono l,
    a.branches.inverse.mono l⟩,m⟩,l⟩

end ContactDisc

end ANNS.ChapterIII.Dynamics.Perez
