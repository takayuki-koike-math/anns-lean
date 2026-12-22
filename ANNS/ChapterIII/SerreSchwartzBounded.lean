module

public import ANNS.ChapterIII.SerreSchwartzImage

/-! # ANNS III.2.132. Bounded subsets of the quotient are totally bounded. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]

theorem IsSchwartz.totallyBounded (s : IsSchwartz E) {K : Set E}
    (hK : IsVonNBounded ℂ K) : TotallyBounded K := by
  classical
  apply totallyBounded_iff_subset_finite_iUnion_nhds_zero.mpr
  intro U hU
  obtain ⟨V,v,t⟩ := s U hU
  obtain ⟨r,b,w⟩ := (hK v).exists_pos
  let c : ℂ := r
  have mem (x : K) : ∃ z ∈ V, c • z = x.val :=
    mem_smul_set.mp (w c (Complex.norm_of_nonneg b.le).ge x.property)
  choose z hz e using mem
  obtain ⟨I,i,f,d⟩ := t c
  let p : K → I := fun x => f (z x)
  let : Finite (range p) := (Set.toFinite (range p)).to_subtype
  let a : range p → K := fun j => j.property.choose
  have ha (j : range p) : p (a j) = j.val := j.property.choose_spec
  refine ⟨range fun j => (a j).val,finite_range _,fun x hx => ?_⟩
  let y : K := ⟨x,hx⟩
  let j : range p := ⟨p y,y,rfl⟩
  refine mem_iUnion₂.mpr ⟨_,mem_range_self j,mem_vadd_set.mpr ⟨y.val-(a j).val,?_,?_⟩⟩
  · have h := d _ (hz y) _ (hz (a j)) (ha j).symm
    rwa [smul_sub,e,e] at h
  · change (a j).val + (y.val - (a j).val) = y.val
    abel

end ANNS.ChapterIII.SupportDuality

