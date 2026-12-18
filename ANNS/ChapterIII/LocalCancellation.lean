module

public import ANNS.ChapterIII.MeromorphicEquality
public import ANNS.ChapterIII.ReducedPairs
public import ANNS.ChapterIII.ExtendRegular

/-! # ANNS III.2.64. Reduction of a meromorphic unit on an actual open neighbourhood -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

open Principal

theorem extend_pair (h : IsComplexManifold R) (u : (Q R x)ˣ) :
    ∃ (V : Opens R.space) (hv : x ∈ V) (s t : Sections R.space V),
      Regular R s ∧ Regular R t ∧ ReducedPair u (germAt R hv s) (germAt R hv t) := by
  obtain ⟨_,hd,hf⟩ := (corollary_2_5 h).2 x
  obtain ⟨a,b,hr⟩ := exists_pair u
  obtain ⟨A,ha,s,hs,he⟩ := Principal.extend h (mem_nonZeroDivisors_iff_ne_zero.mp hr.left)
  obtain ⟨B,hb,t,ht,he'⟩ := Principal.extend h (mem_nonZeroDivisors_iff_ne_zero.mp hr.right)
  refine ⟨A ⊓ B,⟨ha,hb⟩,cut inf_le_left s,cut inf_le_right t,hs.cut_section _,ht.cut_section _,?_⟩
  rw [germ_cut,germ_cut,he,he']
  exact hr

theorem local_reduced (h : IsComplexManifold R) (f : (M R U)ˣ) (p : U) :
    ∃ (V : Opens R.space) (_ : p.val ∈ V) (i : V ≤ U) (s t : Sections R.space V),
      ∀ y : V, ReducedPair (atUnit R (U := U) ⟨_,i y.property⟩ f)
        (germAt R y.property s) (germAt R y.property t) := by
  obtain ⟨V,hv,s,t,hs,ht,hp⟩ := extend_pair h (atUnit R p f)
  have h0 : atUnit R p f = atUnit R (U := V) ⟨p.val,hv⟩ (liftUnit hs / liftUnit ht) := by
    rw [map_div,at_lift,at_lift]
    exact hp.eq
  obtain ⟨W,hw,i,j,e⟩ := local_unit_eq _ _ p.property hv h0
  obtain ⟨A,ha,ho,he⟩ := mem_nhds_iff.mp (coprime_near h hs ht hv hp.coprime)
  let B : Opens R.space := ⟨A,ho⟩
  let k : W ⊓ B ≤ V := inf_le_left.trans j
  refine ⟨W ⊓ B,⟨hw,he⟩,inf_le_left.trans i,cut k s,cut k t,fun y ↦ ?_⟩
  rw [germ_cut,germ_cut]
  let z : W := ⟨y.val,y.property.1⟩
  let w : V := ⟨y.val,k y.property⟩
  have h1 := congrArg (atUnit R z) e
  rw [atUnit_res,atUnit_res,map_div,at_lift,at_lift] at h1
  exact ⟨hs w,ht w,ha y.property.2 _,(fraction_iff (hs w) (ht w)).mp h1⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
