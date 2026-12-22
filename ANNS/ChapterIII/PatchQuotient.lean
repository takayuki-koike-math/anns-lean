module

public import Oka.ProperQuotientCountable

/-! # ANNS III.2.187. Extending a quotient by the diagonal outside an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1370000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PatchQuotient

open Set Filter
open scoped Topology
variable {X Y : Type} [TopologicalSpace X]
variable {V : Opens X} (q : V → Y)

/-- Extend the equivalence relation by singleton classes. -/
def relation : Setoid X where
  r x y := x = y ∨ (∃ (i : x ∈ V) (j : y ∈ V), q ⟨x,i⟩ = q ⟨y,j⟩)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | ⟨i,j,e⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨j,i,e.symm⟩
    · rintro x y z (rfl | ⟨i,j,e⟩) h
      · exact h
      rcases h with rfl | ⟨_,k,b⟩
      · exact Or.inr ⟨i,j,e⟩
      · exact Or.inr ⟨i,k,e.trans b⟩

abbrev Space := Quotient (relation q)
def pt (x : X) : Space q := Quotient.mk (relation q) x
theorem quotient : Topology.IsQuotientMap (pt q) :=
  isQuotientMap_quotient_mk' (s := relation q)

def map : TopCat.of X ⟶ TopCat.of (Space q) :=
  TopCat.ofHom ⟨pt q,(quotient q).continuous⟩

theorem same (x y : X) : pt q x = pt q y ↔
    x = y ∨ (∃ (i : x ∈ V) (j : y ∈ V), q ⟨x,i⟩ = q ⟨y,j⟩) := Quotient.eq

theorem same_on (x y : V) : q x = q y ↔ pt q x.val = pt q y.val := by
  refine ⟨fun e => (same q _ _).mpr (.inr ⟨x.property,y.property,e⟩),fun h => ?_⟩
  rcases (same q _ _).mp h with e | ⟨_,_,b⟩
  · exact congrArg q (Subtype.ext e)
  exact b

theorem saturated (x : V) (z : X) (e : pt q x.val = pt q z) : z ∈ V := by
  rcases (same q _ _).mp e with rfl | ⟨_,i,_⟩
  · exact x.property
  exact i

variable [TopologicalSpace Y]

/-- Nontrivial classes are supported in one compact subset of V. -/
structure Supported : Prop where
  continuous : Continuous q
  compact : ∃ L : Set V, IsCompact L ∧ ∀ x y, q x = q y → x ≠ y → x ∈ L

variable {q} (p : Supported q)
include p

theorem Supported.saturation {C : Set X} (c : IsClosed C) [T2Space X] [T2Space Y] :
    ∃ K : Set X, IsCompact K ∧ pt q ⁻¹' (pt q '' C) = C ∪ K := by
  obtain ⟨L,k,h⟩ := p.compact
  let D := q '' (L ∩ Subtype.val ⁻¹' C)
  have d : IsCompact D :=
    (k.inter_right (c.preimage continuous_subtypeVal)).image p.continuous
  refine ⟨_,(k.inter_right (d.isClosed.preimage p.continuous)).image continuous_subtypeVal,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,e⟩
    by_cases w : x = y
    · exact Or.inl (w ▸ hx)
    obtain ⟨i,j,b⟩ := ((same q _ _).mp e).resolve_left w
    have n : (⟨x,i⟩ : V) ≠ ⟨y,j⟩ := fun t => w (congrArg Subtype.val t)
    exact Or.inr ⟨⟨y,j⟩,⟨h _ _ b.symm n.symm,⟨⟨x,i⟩,⟨h _ _ b n,hx⟩,b⟩⟩,rfl⟩
  · rintro (hy | ⟨y,⟨_,x,⟨_,hx⟩,b⟩,rfl⟩)
    · exact ⟨y,hy,rfl⟩
    · exact ⟨x.val,hx,(same_on q x y).mp b⟩

variable [T2Space X] [T2Space Y]

theorem Supported.proper : IsProperMap (pt q) := by
  apply isProperMap_iff_isClosedMap_and_compact_fibers.mpr
  refine ⟨(quotient q).continuous,?_,?_⟩
  · intro C c
    obtain ⟨K,k,e⟩ := p.saturation c
    exact (quotient q).isCoinducing.isClosed_preimage.mp (e.symm ▸ c.union k.isClosed)
  · intro y
    obtain ⟨x,rfl⟩ := (quotient q).surjective y
    obtain ⟨K,k,e⟩ := p.saturation (isClosed_singleton (x := x))
    rw [image_singleton] at e
    rw [e]
    exact isCompact_singleton.union k

theorem Supported.hausdorff : T2Space (Space q) := by
  apply t2_iff_isClosed_diagonal.mpr
  have e : diagonal (Space q) = Prod.map (pt q) (pt q) '' diagonal X := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨z,a⟩ := (quotient q).surjective x
      exact ⟨(z,z),rfl,Prod.ext a (a.trans h)⟩
    · rintro ⟨⟨x,y⟩,h,e⟩
      exact (congrArg Prod.fst e).symm.trans
        ((congrArg (pt q) h).trans (congrArg Prod.snd e))
  rw [e]
  exact (p.proper.prodMap p.proper).isClosedMap _ isClosed_diagonal

theorem Supported.countable [SecondCountableTopology X] :
    SecondCountableTopology (Space q) :=
  Oka.Grauert.SteinFactor.proper_countable p.proper (quotient q).surjective

theorem Supported.locally_compact [LocallyCompactSpace X] : LocallyCompactSpace (Space q) := by
  let := p.hausdorff
  have : WeaklyLocallyCompactSpace (Space q) := by
    constructor
    intro z
    obtain ⟨K,hK,i,_⟩ := exists_compact_between (p.proper.isCompact_preimage
      (isCompact_singleton (x := z))) isOpen_univ (subset_univ _)
    have ho := p.proper.isClosedMap (interior K)ᶜ isOpen_interior.isClosed_compl
    have hw : z ∈ (pt q '' (interior K)ᶜ)ᶜ := by
      rintro ⟨x,hx,e⟩
      exact hx (i e)
    refine ⟨_,hK.image (quotient q).continuous,mem_of_superset (ho.isOpen_compl.mem_nhds hw) ?_⟩
    intro y hy
    obtain ⟨x,rfl⟩ := (quotient q).surjective y
    exact ⟨x,interior_subset (Classical.byContradiction fun h => hy ⟨x,h,rfl⟩),rfl⟩
  infer_instance

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PatchQuotient

