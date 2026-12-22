module

public import ANNS.ChapterIII.SeparateSplit

/-! # ANNS III.2.71–72. Full inverse images of the two open neighborhoods -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings

/-- The neighborhood contains all of W and misses Z. The two neighborhoods
may overlap anywhere outside W ∪ Z. -/
structure Side (i : T ⟶ R) (W Z : Set R.space) : Prop where
  covers : W ⊆ range i.val.base
  avoids : range i.val.base ⊆ Zᶜ

theorem Side.disjoint (a : Side i W Z) : Disjoint W Z :=
  Set.disjoint_left.mpr (fun _ hw => a.avoids (a.covers hw))

theorem Side.above (a : Side i W Z) (D : Square i ρ π) :
    Side D.lift (π.val.base ⁻¹' W) (π.val.base ⁻¹' Z) := by
  refine ⟨D.above_support a.covers,?_⟩
  rw [D.full]
  exact preimage_mono a.avoids

theorem avoid_square [LocallyRingedSpace.IsOpenImmersion b.val]
    (a : Over π W) (hb : range b.val.base ⊆ Wᶜ) :
    Nonempty (Square b (𝟙 L) π) := by
  have := a.open_comp
  have hh : range b.val.base ⊆ range (Modification.incl π a.analytic ≫ π).val.base :=
    by rwa [a.range]
  obtain ⟨j,hj,e⟩ := sub_open _ _ hh
  let l := j ≫ Modification.incl π a.analytic
  have he : l ≫ π = b := (Category.assoc _ _ _).trans e
  have eq (x : L.space) : π.val.base (l.val.base x) = b.val.base x := map_comp _ _ he x
  refine ⟨⟨l,comp_open _ _,he.trans (Category.id_comp b).symm,?_⟩⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,(eq x).symm⟩
  rintro ⟨x,hx⟩
  have hy := hb (show π.val.base y ∈ range b.val.base from ⟨x,hx⟩)
  exact ⟨x,(a.away.injective hy (hx.symm.trans (eq x).symm)).symm⟩

theorem smooth_on_side [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : SmoothOff R (W ∪ Z)) (hs : W ⊆ range i.val.base)
    (k : IsComplexManifold T) : SmoothOff R Z := by
  intro x hx
  by_cases hw : x ∈ W
  · obtain ⟨y,rfl⟩ := hs hw
    obtain ⟨m,hm⟩ := k.chart y
    exact ⟨m,hm.open_image i⟩
  exact h x (not_or.mpr ⟨hw,hx⟩)

theorem smooth_after (D : Square i ρ π) (a : Over π W)
    (h : SmoothOff R (W ∪ Z)) (hs : W ⊆ range i.val.base)
    (k : IsComplexManifold S) : SmoothOff G (π.val.base ⁻¹' Z) := by
  apply smooth_on_side (i := D.lift) _ (D.above_support hs) k
  rw [← preimage_union]
  intro y hy
  obtain ⟨L,b,hb,hf,hg⟩ := a.away
  have hw : π.val.base y ∉ W := fun hw => hy (Or.inl hw)
  obtain ⟨x,rfl⟩ := hf.ge hw
  obtain ⟨m,hm⟩ := h _ hy
  exact ⟨m,(ModeledAt.open_iff b).mpr ((ModeledAt.open_iff (b ≫ π)).mp hm)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
