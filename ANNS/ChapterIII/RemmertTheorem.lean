module

public import ANNS.ChapterIII.RemmertModel
public import ANNS.ChapterIII.ContractionHull

/-! # ANNS III.2.184. Remmert reduction of every holomorphically convex complex space -/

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
variable (h : IsComplexSpace R)

theorem original_hull (K : Set R.space) :
    Oka.Grauert.Forster.hull (OkaSpace.analytic h) K = HolomorphicHull R K := by
  have a (s : Sections R.space ⊤) (x : R.space) :
      Oka.Grauert.Forster.value (X := OkaSpace.analytic h) s x =
        R.value (U := ⊤) ⟨x,trivial⟩ s := reduction_value h s x
  ext x
  exact forall_congr' fun s => forall_congr' fun r =>
    imp_congr (forall_congr' fun y => imp_congr_right fun _ =>
      by rw [a s y]) (by rw [a s x])

theorem original_convex (c : HolomorphicallyConvex R) :
    Oka.Grauert.Forster.HolomorphicallyConvex (OkaSpace.analytic h) :=
  fun K k => (original_hull h K).symm ▸ c K k

include h in
/-- The inverse image of any analytic subset of the target is analytic
    on the reduction. Compare the two quotient maps on points, without
    identifying their reduced structure sheaves. -/
theorem remmert_general (c : HolomorphicallyConvex R) :
    ∃ (T : LocRingSpC) (f : R ⟶ T), IsReduction f := by
  let H := original_convex h c
  let W := RemmertModel.target H
  let T := OkaSpace.object W
  let k := OkaSpace.complex W
  let g := RemmertModel.projection H
  let f : R ⟶ T := OkaSpace.map g
  have p := RemmertModel.is_projection H
  have i : IsIso (structureMap f) := (iso_iff_bijective _).mpr p.sections
  have v : HolomorphicallyConvex T :=
    convex_image f p.proper p.onto (p.sections ⊤).surjective c
  let := k.hausdorff
  let := k.countable
  let := remark_2_30 k
  refine ⟨T,f,k,?_,p.proper,i⟩
  apply (stein_iff_oka k).mpr
  apply Oka.Grauert.Convexity.no_compact (ThickModel.atlas k) (reduced_convex k v)
  intro K d a
  exact RemmertModel.image_finite H (K := K) d
    (Oka.Grauert.analytic_preimage (ThickModel.reducedMap h k f) a)

include h in
/-- Existence and unique factorization for the stated direct image on X. -/
theorem remmert_unique (c : HolomorphicallyConvex R) :
    ∃ (T : LocRingSpC) (f : R ⟶ T), IsReduction f ∧ Function.Surjective f.val.base ∧
      (∀ y, IsConnected (f.val.base ⁻¹' {y})) ∧
      (∀ x, f.val.base ⁻¹' {f.val.base x} = equalValues R x) ∧
      ∀ (S : LocRingSpC) (g : R ⟶ S), IsReduction g → ∃! e : T ≅ S, f ≫ e.hom = g := by
  obtain ⟨T,f,p⟩ := remmert_general h c
  exact ⟨T,f,p,p.onto h,p.connected h,p.fibre,fun _ _ b => p.unique h b⟩

include h in
theorem fibre_general (c : HolomorphicallyConvex R) (x : R.space) :
    IsCompact (equalValues R x) ∧ AnalyticSubset R (equalValues R x) ∧
      IsConnected (equalValues R x) := by
  obtain ⟨T,f,p⟩ := remmert_general h c
  rw [← p.fibre x]
  refine ⟨p.proper.isCompact_preimage isCompact_singleton,?_,p.connected h _⟩
  let := p.complex.hausdorff
  exact (ThickModel.analytic_iff h).mpr
    (Oka.Grauert.analytic_preimage (ThickModel.reducedMap h p.complex f)
      ((ThickModel.atlas p.complex).analytic_finite (finite_singleton _)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction
