module

public import ANNSUedaBridge.FormalCylinderRepresent

/-! # ANNS IV.2.10. The natural isomorphism on sections over all opens -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

def expandAt (z : V) (r : ℕ) : Sec V r →+* PS r (G d) :=
  (expand (up r z).val).toRingHom.comp
    ((Pi.evalRingHom _ (up r z)).comp
      (Model.sections (equations U r) (sliceOpen V r)).subtype)

theorem section_ext {s t : Sec V r} (h : ∀ z, expandAt z r s = expandAt z r t) : s = t := by
  apply Subtype.ext
  funext p
  obtain ⟨z,rfl⟩ := up_surjective V r p
  exact (expand (up r z).val).injective (h z)

def assemble (s : Series V r) : Family V r :=
  fun p => (expand p.val).symm (pointSeries r (down r p) s)

theorem expansion_assemble (s : Series V r) (z : V) :
    expansion (assemble s) z = pointSeries r z s := by
  rw [expansion,assemble,RingEquiv.apply_symm_apply,down_up]

theorem assemble_regular (s : Series V r) :
    Model.Regular (equations U r) (assemble s) := by
  apply family_regular
  rw [show expansion (assemble s) = _ from funext (expansion_assemble s)]
  exact series_regular s

def realizeSeries (V : Opens U) (r : ℕ) : Series V r →+* Sec V r where
  toFun s := ⟨assemble s,assemble_regular s⟩
  map_one' := Subtype.ext (funext fun p => by
    change (expand p.val).symm (pointSeries r (down r p) 1) = 1
    rw [map_one,map_one])
  map_zero' := Subtype.ext (funext fun p => by
    change (expand p.val).symm (pointSeries r (down r p) 0) = 0
    rw [map_zero,map_zero])
  map_add' s t := Subtype.ext (funext fun p => by
    change assemble (s+t) p = assemble s p + assemble t p
    simp only [assemble,map_add])
  map_mul' s t := Subtype.ext (funext fun p => by
    change assemble (s*t) p = assemble s p * assemble t p
    simp only [assemble,map_mul])

theorem expand_realize (s : Series V r) (z : V) :
    expandAt z r (realizeSeries V r s) = pointSeries r z s :=
  expansion_assemble s z

theorem realize_bijective (V : Opens U) (r : ℕ) : Bijective (realizeSeries V r) := by
  refine ⟨fun s t h => series_ext fun z => ?_,fun s => ?_⟩
  · rw [← expand_realize,← expand_realize,h]
  · obtain ⟨t,ht,_⟩ := extract s
    exact ⟨t,section_ext fun z => (expand_realize t z).trans (ht z)⟩

/-- Coefficients are holomorphic on the same open V. -/
def sections (V : Opens U) (r : ℕ) : Series V r ≃+* Sec V r :=
  RingEquiv.ofBijective _ (realize_bijective V r)

theorem expand_sections (s : Series V r) (z : V) :
    expandAt z r (sections V r s) = pointSeries r z s :=
  expand_realize s z

theorem sections_natural (s : Series V r) (i : W ⟶ V) :
    Model.restrict (equations U r) (sliceMap r i) (sections V r s) =
      sections W r (restrictSeries r i s) := by
  apply section_ext
  intro z
  rw [expand_sections,point_restrict]
  exact expand_sections s ⟨z.val,i.le z.property⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
