module

public import ANNS.ChapterIII.PureByBranches
public import ANNS.ChapterIII.ComplexSecondCoherence

/-! # ANNS III.2.46. Irreducibility of analytic subsets versus their canonical reduced spaces -/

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

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

theorem Irreducible.image (i : R ⟶ T) (hi : Irreducible R E) :
    Irreducible T (i.val.base '' E) := by
  refine ⟨hi.1.image _,?_⟩
  intro A B ha hb hs
  have he := image_subset_iff.mp hs
  rw [Set.preimage_union] at he
  exact (hi.2 _ _ (analytic_preimage ha i) (analytic_preimage hb i) he).imp
    image_subset_iff.mpr image_subset_iff.mpr

theorem range_irreducible (i : R ⟶ T) (hi : Branches.GloballyIrreducible R) :
    Irreducible T (range i.val.base) := by
  rw [← image_univ]
  exact Irreducible.image i (whole.mpr hi)

theorem space_iff (K : DefiningIdeal R) (hk : LocallyFinitelyGenerated K.asModule) :
    Branches.GloballyIrreducible K.object ↔ Irreducible R K.support := by
  constructor
  · intro hi
    rw [← K.inclusion_range]
    exact range_irreducible K.inclusionMap hi
  intro hi
  obtain ⟨x,hx⟩ := hi.1
  refine ⟨⟨⟨x,hx⟩⟩,?_⟩
  intro A B ha hb hu
  have hs : K.support ⊆ K.j '' A ∪ K.j '' B := by
    rw [← image_union,hu,image_univ]
    exact K.inclusion_range.ge
  have h1 (S : Set K.base) (he : K.support ⊆ K.j '' S) : S = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨y,hy,hy'⟩ := he z.property
    exact (show y = z from Subtype.ext hy') ▸ hy
  exact (hi.2 _ _ (IdealComparison.image_analytic K A hk ha)
    (IdealComparison.image_analytic K B hk hb) hs).imp (h1 A) (h1 B)

theorem canonical_iff (h : IsComplexSpace R) (ha : AnalyticSubset R E) :
    Branches.GloballyIrreducible (vanishing R E).object ↔ Irreducible R E := by
  rw [space_iff _ (theorem_2_163 h ha).1,support_vanishing ha]

theorem Irreducible.pure (hi : Irreducible R E) (h : IsComplexSpace R) (ha : AnalyticSubset R E) :
    ∃ n : ℕ, Dimension.Pure (vanishing R E).object n :=
  Dimension.corollary_2_46 (canonical h ha).2.1 ((canonical_iff h ha).mpr hi)

theorem Irreducible.constant (hi : Irreducible R E) (h : IsComplexSpace R)
    (ha : AnalyticSubset R E) (hx : x ∈ E) (hp : p ∈ E) :
    Dimension.ofGerm R x (setGerm R x E) = Dimension.ofGerm R p (setGerm R p E) := by
  obtain ⟨n,_,he⟩ := hi.pure h ha
  let i : (vanishing R E).base := ⟨x,(support_vanishing ha).ge hx⟩
  let j : (vanishing R E).base := ⟨p,(support_vanishing ha).ge hp⟩
  exact (Dimension.closed_germ E i).symm.trans
    ((he i).trans ((he j).symm.trans (Dimension.closed_germ E j)))

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
