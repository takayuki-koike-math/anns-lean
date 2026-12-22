module

public import ANNS.ChapterIII.TowerSeparateOpen

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
variable {ι : Type} [Countable ι]

/-- Simultaneous resolution on a disjoint union of open charts. -/
theorem assemble (U : ι → Opens R.space)
    (h : IsComplexSpace R) (hr : Reduced R)
    (sep : Pairwise fun i j => Disjoint (U i : Set R.space) (U j : Set R.space))
    (cover : ∀ x ∈ singular R, ∃ i, x ∈ U i)
    (a : ∀ i, Parallel.Resolvable (R.restrict (U i))) :
    Parallel.Resolved R := by
  let V := iSup U
  let b := LocRingSpC.inclusion R V
  have hs : singular R ⊆ range b.val.base := by
    rw [OpenLift.incl_range]
    exact fun x hx => Opens.mem_iSup.mpr (cover x hx)
  apply (neighbourhood_iff b h hr hs).mpr
  have f (i : ι) : range (R.inclusion (U i)).val.base ⊆ range b.val.base := by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    exact le_iSup U i
  choose g hg he using fun i => sub_open (R.inclusion (U i)) b (f i)
  let P : Parallel.Family ι (R.restrict V) :=
    {obj := fun i => R.restrict (U i), proj := g}
  have e (i : ι) (y : (R.restrict (U i)).space) :
      b.val.base ((g i).val.base y) = (R.inclusion (U i)).val.base y := by
    change (g i ≫ b).val.base y = _
    rw [he]
  refine P.resolve ⟨hg,?_,?_⟩ (space_out b h) (ReducedFunctions.reduced_open b hr) a
  · intro x
    have u : b.val.base x ∈ V := x.property
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp u
    refine ⟨i,⟨b.val.base x,hi⟩,(embedding b).injective ?_⟩
    exact e i _
  · intro i j p q eq
    have eq' := congrArg b.val.base (show (g i).val.base p = (g j).val.base q from eq)
    rw [e,e] at eq'
    by_contra hne
    have hp : (R.inclusion (U i)).val.base p ∈ U i := p.property
    rw [eq'] at hp
    exact disjoint_left.mp (sep hne) hp q.property

/-- Different models can be used over disjoint relatively open pieces of the
singular locus. The models need not agree on their original overlap. -/
theorem closed_parts (h : IsComplexSpace R) (hr : Reduced R)
    (F : ι → Set R.space) (U : ι → Opens R.space)
    (closed : ∀ i, IsClosed (F i)) (inside : ∀ i, F i ⊆ U i)
    (avoid : ∀ i j, i ≠ j → Disjoint (F i) (U j : Set R.space))
    (cover : ∀ x ∈ singular R, ∃ i, x ∈ F i)
    (a : ∀ i, Parallel.Resolvable (R.restrict (U i))) :
    Parallel.Resolved R := by
  have := h.hausdorff
  have := h.countable
  have := remark_2_30 h
  obtain ⟨V,hF,hV,dis⟩ := disjoint_open F U closed inside avoid
  refine assemble V h hr dis ?_ ?_
  · intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨i,hF i hi⟩
  · intro i
    obtain ⟨j,hj,_⟩ := sub_open (R.inclusion (V i)) (R.inclusion (U i)) (by
      rw [OpenLift.incl_range,OpenLift.incl_range]
      exact hV i)
    exact (a i).pull j

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
