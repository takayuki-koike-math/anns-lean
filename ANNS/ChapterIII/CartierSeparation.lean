module

public import ANNS.ChapterIII.MeromorphicGermUnits
public import ANNS.ChapterIII.CartierLocal

/-! # ANNS III.2.67. Equality in the local quotient is equality on a neighborhood -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

variable {d : Section R U} {e : Section R V}

theorem section_equation (d : Section R U) (hx : x ∈ U) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U) (f : (M R W)ˣ),
      principal R W f = restrict i d := by
  obtain ⟨W,hw,i,f,hf⟩ := d.property ⟨x,hx⟩
  exact ⟨W,hw,i.le,f,Subtype.ext (funext hf)⟩

theorem near_principal {f g : (M R U)ˣ} (hx : x ∈ U)
    (he : classAt R (U := U) ⟨x,hx⟩ f = classAt R (U := U) ⟨x,hx⟩ g) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U),
      restrict i (principal R U f) = restrict i (principal R U g) := by
  have h : atUnit R (U := U) ⟨x,hx⟩ (f/g) ∈ (unitMap _).range := by
    rw [map_div]; exact class_eq.mp he
  obtain ⟨W,hx,i,hi⟩ := unit_near hx h
  rw [map_div] at hi
  exact ⟨W,hx,i,(principal_eq_iff _ _).mpr hi⟩

theorem near_equal (hx : x ∈ U) (hy : x ∈ V) (he : d.val ⟨x,hx⟩ = e.val ⟨x,hy⟩) :
    ∃ (W : Opens R.space) (_ : x ∈ W) (i : W ≤ U) (j : W ≤ V), restrict i d = restrict j e := by
  obtain ⟨A,ha,i,f,hf⟩ := section_equation d hx
  obtain ⟨B,hb,j,g,hg⟩ := section_equation e hy
  have h : classAt R (U := A ⊓ B) ⟨x,ha,hb⟩ (resUnit inf_le_left f) =
      classAt R (U := A ⊓ B) ⟨x,ha,hb⟩ (resUnit inf_le_right g) :=
    (congrArg (fun z : Section R A ↦ z.val ⟨x,ha⟩) hf).trans
      (he.trans (congrArg (fun z : Section R B ↦ z.val ⟨x,hb⟩) hg).symm)
  obtain ⟨W,hw,k,hk⟩ := near_principal _ h
  refine ⟨W,hw,k.trans (inf_le_left.trans i),k.trans (inf_le_right.trans j),?_⟩
  rw [← principal_res,← principal_res,hf,hg] at hk
  exact hk

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
