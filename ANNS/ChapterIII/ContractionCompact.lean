module

public import ANNS.ChapterIII.ContractionMap
public import ANNS.ChapterIII.OkaProperImages
public import ANNS.ChapterIII.IrreducibleClosedSpace

/-! # ANNS III.2.183. Compact irreducible analytic subsets and fibres -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open SteinFactorization
variable {f : R ⟶ T} (h : IsComplexSpace R)
open Filter
open scoped Topology
variable {Z A : Set R.space}
variable (p : IsContraction f)

theorem finite_analytic (k : IsComplexSpace T) {L : Set T.space} (a : L.Finite) :
    AnalyticSubset T L := by
  let := k.hausdorff
  exact (ThickModel.analytic_iff k).mpr ((ThickModel.atlas k).analytic_finite a)

include h in
theorem single_of_finite (u : Components.Irreducible R Z) (a : Z.Finite) :
    Z.Subsingleton := by
  intro x hx y hy
  have t := u.2 {x} (Z \ {x}) (finite_analytic h (finite_singleton _))
    (finite_analytic h a.sdiff) (fun w hw => or_iff_not_imp_left.mpr fun e => ⟨hw,e⟩)
  exact t.elim (fun z => (show y = x from z hy).symm) fun z => ((z hx).2 rfl).elim

include h in
theorem compact_image (i : IsReduction f) (a : AnalyticSubset R Z) (c : IsCompact Z) :
    (f.val.base '' Z).Finite := by
  let := i.complex.hausdorff
  let := i.complex.countable
  let := remark_2_30 i.complex
  let := isCompact_iff_compactSpace.mp c
  have d := analytic_proper_image f h i.complex a
    (Continuous.isProperMap (Y := T.space) (i.proper.continuous.comp continuous_subtypeVal))
  exact Oka.Grauert.Convexity.finite_compact (X := T.space) (ThickModel.atlas i.complex)
    (i.stein.oka i.complex) (c.image i.proper.continuous) ((ThickModel.analytic_iff i.complex).mp d)

include h in
theorem contracted (i : IsReduction f) (a : AnalyticSubset R Z) (c : IsCompact Z)
    (u : Components.Irreducible R Z) (b : Z.Infinite) :
    Z ⊆ exceptional f := by
  have t := single_of_finite i.complex (u.image f) (compact_image h i a c)
  intro x hx
  exact b.mono (show Z ⊆ f.val.base ⁻¹' {f.val.base x} from fun y hy =>
    t (mem_image_of_mem _ hy) (mem_image_of_mem _ hx))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

