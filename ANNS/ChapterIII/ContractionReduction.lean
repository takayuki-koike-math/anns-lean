module

public import ANNS.ChapterIII.ContractionConvexity
public import ANNS.ChapterIII.SteinFactorization
public import Oka.AnalyticSpaceSteinProjection

/-! # ANNS III.2.184. The Remmert projection and its universal property, including nilpotents -/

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
variable {S W : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
variable (h : IsComplexSpace R)

/-- An intrinsic Remmert reduction. The direct image condition is the
    isomorphism of the natural morphism of sheaves of commutative rings. -/
structure IsReduction (f : R ⟶ T) : Prop where
  complex : IsComplexSpace T
  stein : SteinSpace T
  proper : IsProperMap f.val.base
  structure_iso : IsIso (structureMap f)

theorem pull_value (f : R ⟶ T) (a : Sections T.space ⊤) (x : R.space) :
    R.value (U := ⊤) ⟨x,trivial⟩ (f.val.c.app (op ⊤) a) =
      T.value (U := ⊤) ⟨f.val.base x,trivial⟩ a :=
  LocRingSpC.remark_3_95 f (V := ⊤) ⟨x,trivial⟩ a

theorem identifies (f : R ⟶ T) (k : SeparatesPoints T)
    {x y : R.space} (m : y ∈ equalValues R x) : f.val.base y = f.val.base x := by
  by_contra t
  obtain ⟨a,e⟩ := k _ _ t
  exact e ((pull_value f a y).symm.trans ((m _).trans (pull_value f a x)))

namespace IsReduction
variable (p : IsReduction f)
include p

theorem projection :
    Oka.Grauert.AnalyticSpace.SteinProjection (OkaSpace.holomorphic h p.complex f) :=
  ⟨p.proper,(Oka.Grauert.Evaluated.iso_iff _).mpr
    ((iso_iff_bijective f).mp p.structure_iso)⟩

include h in
theorem onto : Function.Surjective f.val.base := (p.projection h).onto

include h in
theorem connected (y : T.space) : IsConnected (f.val.base ⁻¹' {y}) :=
  (p.projection h).connected y

theorem descends (U : Opens T.space) : Function.Bijective (f.val.c.app (op U)) :=
  (iso_iff_bijective f).mp p.structure_iso U

theorem fibre (x : R.space) : f.val.base ⁻¹' {f.val.base x} = equalValues R x := by
  ext y
  refine ⟨fun e a => ?_,fun u => identifies f p.stein.2 u⟩
  change f.val.base y = f.val.base x at e
  obtain ⟨b, rfl⟩ := (p.descends ⊤).surjective a
  rw [pull_value,pull_value,e]

include h in
theorem universal (k : IsComplexSpace S) (s : SeparatesPoints S) (g : R ⟶ S) :
    ∃! l : T ⟶ S, f ≫ l = g := by
  have c (x y : R.space) (d : f.val.base x = f.val.base y) :
      g.val.base x = g.val.base y :=
    identifies g s ((p.fibre y) ▸ (show x ∈ f.val.base ⁻¹' {f.val.base y} from d))
  obtain ⟨l,e,w⟩ := (p.projection h).descend (OkaSpace.holomorphic h k g) c
  refine ⟨OkaSpace.map l,congrArg OkaSpace.map e,fun u hu => ?_⟩
  have t := w (OkaSpace.holomorphic p.complex k u) (
    (OkaSpace.holomorphic_comp h p.complex f k u).symm.trans (congrArg (OkaSpace.holomorphic h k) hu))
  exact congrArg OkaSpace.map t

include h in
theorem unique (b : IsReduction g) : ∃! e : T ≅ S, f ≫ e.hom = g := by
  obtain ⟨u,hu,wu⟩ := p.universal h b.complex b.stein.2 g
  obtain ⟨v,hv,_⟩ := b.universal h p.complex p.stein.2 f
  have i : u ≫ v = 𝟙 T := (p.universal h p.complex p.stein.2 f).unique
    (by rw [← Category.assoc,hu,hv]) (Category.comp_id f)
  have j : v ≫ u = 𝟙 S := (b.universal h b.complex b.stein.2 g).unique
    (by rw [← Category.assoc,hv,hu]) (Category.comp_id g)
  exact ⟨⟨u,v,i,j⟩,hu,fun e he => Iso.ext (wu e.hom he)⟩
end IsReduction

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

