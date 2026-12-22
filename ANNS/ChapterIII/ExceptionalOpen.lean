module

public import ANNS.ChapterIII.ContractionTheorem
public import ANNS.ChapterIII.OkaProperImages
public import Oka.AnalyticSetsDescent

/-! # ANNS III.2.187. The ambient maximal compact locus of an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1470000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Contraction SteinFactorization
variable {f : R ⟶ T} {A B Z : Set R.space} {U V : Opens R.space}
variable (h : IsComplexSpace R)

/-- Image of a compact analytic subset by a holomorphic map. -/
theorem image_compact (f : R ⟶ T) (h : IsComplexSpace R) (k : IsComplexSpace T)
    (a : AnalyticSubset R Z) (c : IsCompact Z) : AnalyticSubset T (f.val.base '' Z) := by
  let := k.hausdorff
  let := isCompact_iff_compactSpace.mp c
  exact analytic_proper_image f h k a
    (@Continuous.isProperMap Z T.space _ _ _ _ _ (f.val.base.hom.continuous.comp continuous_subtypeVal))

theorem irreducible_image (f : R ⟶ T) (i : Components.Irreducible R Z) :
    Components.Irreducible T (f.val.base '' Z) := by
  refine ⟨i.1.image _, fun A B a b s => ?_⟩
  exact (i.2 _ _ (analytic_preimage a f) (analytic_preimage b f)
    (image_subset_iff.mp s)).imp image_subset_iff.mpr image_subset_iff.mpr

include h in
theorem irreducible_of_image (f : R ⟶ T) (k : IsComplexSpace T)
    (u : Function.Injective f.val.base) (a : AnalyticSubset R Z) (c : IsCompact Z)
    (i : Components.Irreducible T (f.val.base '' Z)) : Components.Irreducible R Z := by
  have t (A) (b : AnalyticSubset R A) : AnalyticSubset T (f.val.base '' (Z ∩ A)) :=
    image_compact f h k ((ThickModel.analytic_iff h).mpr
      (Oka.Grauert.AnalyticSets.inter ((ThickModel.analytic_iff h).mp a)
        ((ThickModel.analytic_iff h).mp b))) (c.inter_right (analytic_closed b))
  have v (A) (d : f.val.base '' Z ⊆ f.val.base '' (Z ∩ A)) : Z ⊆ A := by
    intro x hx
    obtain ⟨y,hy,e⟩ := d (mem_image_of_mem _ hx)
    exact (u e) ▸ hy.2
  refine ⟨by obtain ⟨_,x,hx,_⟩ := i.1; exact ⟨x,hx⟩, fun A B b d s =>
    (i.2 _ _ (t A b) (t B d) ?_).imp (v A) (v B)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (s hx).imp (fun w => mem_image_of_mem _ ⟨hx,w⟩) (fun w => mem_image_of_mem _ ⟨hx,w⟩)

theorem range_of_subset (s : Z ⊆ U) : Z ⊆ Set.range (Subtype.val : U → R.space) :=
  fun x hx => ⟨⟨x,s hx⟩,rfl⟩

theorem compact_open (s : Z ⊆ U) (c : IsCompact Z) :
    IsCompact ((Subtype.val : U → R.space) ⁻¹' Z) := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [image_preimage_eq_of_subset (range_of_subset s)]

/-- A subset of the original underlying space. -/
def locus (R : LocRingSpC) (V : Opens R.space) : Set R.space :=
  (Subtype.val : V → R.space) '' compactLocus (R.restrict V)

theorem locus_subset (R : LocRingSpC) (U : Opens R.space) : locus R U ⊆ U := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

include h

theorem subset_locus (s : Z ⊆ U) (c : IsCompact Z) (a : AnalyticSubset R Z)
    (i : Components.Irreducible R Z) (t : Z.Infinite) : Z ⊆ locus R U := by
  let j := LocRingSpC.inclusion R U
  let P := (Subtype.val : U → R.space) ⁻¹' Z
  have k := open_complex h U
  have p : AnalyticSubset (R.restrict U) P := analytic_preimage a j
  have b : IsCompact P := compact_open s c
  have e : j.val.base '' P = Z := image_preimage_eq_of_subset (range_of_subset s)
  have w : Components.Irreducible (R.restrict U) P :=
    irreducible_of_image k j h Subtype.val_injective p b (e.symm ▸ i)
  have m : P ⊆ compactLocus (R.restrict U) := fun _ hx => mem_sUnion.mpr
    ⟨P,⟨b,p,w,(positive_iff_infinite k p b).mpr (t.preimage (range_of_subset s))⟩,hx⟩
  exact e.ge.trans (image_mono m)

theorem locus_mono (l : U ≤ V) : locus R U ⊆ locus R V := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨P,⟨c,a,i,t⟩,w⟩ := mem_sUnion.mp hx
  let j := LocRingSpC.inclusion R U
  have k := open_complex h U
  have s : j.val.base '' P ⊆ (V : Set R.space) := by
    rintro _ ⟨y,_,rfl⟩
    exact l y.property
  exact subset_locus h s (c.image continuous_subtypeVal) (image_compact j k h a c)
    (irreducible_image j i) (Set.Infinite.image Subtype.val_injective.injOn
      ((positive_iff_infinite k a c).mp t)) (mem_image_of_mem _ w)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exceptional

