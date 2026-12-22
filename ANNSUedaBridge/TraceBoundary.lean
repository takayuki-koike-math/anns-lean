module

public import ANNSUedaBridge.TraceLift

/-! # ANNS IV.6.9. Lifting primitives along the same ambient refinement. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext

open TopCat.Presheaf
open ANNS.ChapterII.OrderedCech.Comparison.Trace
variable {X : TopCat.{0}} {Z : Set X} {E : Z → Type} [∀ p, AddCommGroup (E p)]
    {F : AbSheaf X} {P : Coeff E}

namespace Realization
variable (D : Realization F P) {I : Type} {B : I → Opens X} {n : ℕ}

/-- Exactness after restriction to the compact center implies exactness on
an ambient refinement. This also works in higher Čech degrees. -/
theorem exact_near [Trace.PointSeparated Z] (hc : IsCompact Z) (hB : Z ⊆ (iSup B : Opens X))
    (a : A F B (n+1)) (b : A (Trace.inv Z F) (tr Z ∘ B) n)
    (he : d (Trace.inv Z F) (tr Z ∘ B) n b = onC Z F B (n+1) a) :
    ∃ (J : Type) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (s : Refinement B U) (v : A F U n), d F U n v = pull F.obj s (n+1) a := by
  obtain ⟨J,hJ,V,hv,r,hr,c,hc'⟩ :=
    lemma_3_115_i hc ((tr_cover_iff Z B).mpr hB) b B (fun _ => le_rfl)
  let s : Refinement B V := ⟨r.index,hr⟩
  have hz : onC Z F V (n+1) (d F V n c - pull F.obj s (n+1) a) = 0 := by
    rw [map_sub,← d_onC,hc',d_pull,he,onC_pull]
    exact sub_self _
  obtain ⟨U,hu,h,eq⟩ := lemma_3_115_ii hc hv _ hz
  let t : Refinement V U := ⟨id,h⟩
  refine ⟨J,hJ,U,hu,s.comp t,pull F.obj t n c,?_⟩
  rw [map_sub,pull_twice] at eq
  exact (d_pull t c).trans (sub_eq_zero.mp eq)

theorem boundary_near [Trace.PointSeparated Z] (hc : IsCompact Z)
    (c : Cycle P (tr Z ∘ B)) (a : A F B 1)
    (e : cm _ D.iso.hom 1 (onC Z F B 1 a) = c.edges) (hz : c.cohomology = 0) :
    ∃ (J : Type) (_ : Finite J) (U : J → Opens X) (_ : Z ⊆ (iSup U : Opens X))
      (s : Refinement B U) (v : A F U 0), d F U 0 v = pull F.obj s 1 a := by
  obtain ⟨b,hb⟩ := c.zero_iff_boundary.mp hz
  apply exact_near hc ((tr_cover_iff Z B).mp c.total) a (cm _ D.iso.inv 0 b)
  rw [d_cm,hb,← e,cm_comp,D.iso.hom_inv_id,cm_id]

end Realization

end
end ANNS.ChapterIV.GermCohomology
