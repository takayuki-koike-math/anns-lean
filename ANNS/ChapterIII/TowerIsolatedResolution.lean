module

public import ANNS.ChapterIII.TowerSeparateUnion
public import ANNS.ChapterIII.SeparateGermTower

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
open Separated

/-- A tower at an isolated point can be used on an arbitrarily small chart
whose singular locus consists only of that point. -/
theorem isolate (hd : _root_.IsDiscrete (singular R)) {x : R.space}
    (hx : x ∈ singular R) (a : TowerNear R x True) :
    ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ∩ singular R = {x} ∧
      Parallel.Resolvable (R.restrict U) := by
  obtain ⟨T,i,hi,hi',S,ρ,_,t,d⟩ := a
  have b : Parallel.Resolvable T := ⟨S,ρ,d trivial,t⟩
  obtain ⟨V,hV,h⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd x hx
  let U : Opens R.space := ⟨V ∩ range i.val.base,hV.inter (embedding i).isOpen_range⟩
  have hu : x ∈ U := ⟨(h.ge rfl).1,hi'⟩
  refine ⟨U,hu,subset_antisymm (fun y hy => h.le ⟨hy.1.1,hy.2⟩)
    (singleton_subset_iff.mpr ⟨hu,hx⟩),?_⟩
  obtain ⟨j,hj,_⟩ := sub_open (R.inclusion U) i (by
    rw [OpenLift.incl_range]
    exact inter_subset_right)
  exact b.pull j

/-- III.2.72 for isolated singularities reduces to the corresponding germs.
There is no global bound on the number of blowups needed at each point. -/
theorem isolated_iff (h : IsComplexSpace R) (hr : Reduced R)
    (hd : _root_.IsDiscrete (singular R)) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, TowerNear R x True := by
  constructor
  · rintro ⟨S,ρ,k,_,_,d,t,_⟩ x _
    exact ⟨R,𝟙 R,iso_open (Iso.refl R),⟨x,rfl⟩,S,ρ,k,⟨t⟩,fun _ => d⟩
  intro a
  have := h.hausdorff
  have := h.countable
  have : Countable (singular R) := countable_coe_iff.mpr
    ((singular_closed R).isLindelof.countable_of_isDiscrete hd)
  choose U hx eq b using fun x : singular R => isolate hd x.property (a x x.property)
  refine closed_parts h hr (fun x : singular R => {x.val}) U (fun _ => isClosed_singleton)
    (fun i => singleton_subset_iff.mpr (hx i)) ?_ (fun x hx => ⟨⟨x,hx⟩,rfl⟩) b
  intro i j hne
  refine disjoint_left.mpr ?_
  rintro y rfl hy
  exact hne (Subtype.ext ((eq j).le ⟨hy,i.property⟩))

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
