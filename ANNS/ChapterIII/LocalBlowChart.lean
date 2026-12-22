module

public import ANNS.ChapterIII.LocalBlowComposition
public import ANNS.ChapterIII.NaturalExt
public import ANNS.ChapterIII.MarkedValuesOver

/-! # ANNS III.2.71–72. Uniqueness on the overlap of two open modifications -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1130000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel

/-- A proper modification over an open of the common base. Arbitrary
open embeddings are allowed as representatives of the open. -/
structure Chart (W : Set R.space) where
  base : LocRingSpC
  top : LocRingSpC
  incl : base ⟶ R
  proj : top ⟶ base
  opened : LocallyRingedSpace.IsOpenImmersion incl.val
  proper : Over proj (incl.val.base ⁻¹' W)

namespace Chart
attribute [local instance] opened
variable (C : Chart W)

def region : Opens R.space := ⟨range C.incl.val.base,C.opened.base_open.isOpen_range⟩
def map : C.top ⟶ R := C.proj ≫ C.incl

theorem inside (x : C.top.space) : C.map.val.base x ∈ C.region :=
  ⟨C.proj.val.base x,rfl⟩

theorem range_map : range C.map.val.base = (C.region : Set R.space) := by
  refine Subset.antisymm (range_subset_iff.mpr C.inside) ?_
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := C.proper.onto y
  exact ⟨x,rfl⟩

theorem compact (c : K ⊆ C.region) (k : IsCompact K) :
    IsCompact (C.map.val.base ⁻¹' K) :=
  C.proper.proper.isCompact_preimage (compact_preimage_open C.incl c k)

theorem dense : Dense (C.map.val.base ⁻¹' Wᶜ) := C.proper.dense

theorem injective_off {x y : C.top.space}
    (h : C.map.val.base y ∉ W) (e : C.map.val.base x = C.map.val.base y) :
    x = y :=
  Marked.away_injective C.proper h ((embedding C.incl).injective e)

theorem unique {f g : T ⟶ C.top} (h : IsComplexSpace T) (r : Reduced T)
    (d : Dense ((g ≫ C.map).val.base ⁻¹' Wᶜ)) (e : f ≫ C.map = g ≫ C.map) : f = g := by
  let _ : T2Space C.top.space.toPresheafedSpace := C.proper.source.hausdorff
  apply NaturalTower.equal_base h r
  have l : (g ≫ C.map).val.base ⁻¹' Wᶜ ⊆ {x | f.val.base x = g.val.base x} :=
    fun x hx => C.injective_off hx (map_comp _ _ e x)
  have c := closure_minimal l
    (isClosed_eq (show Continuous (fun x : T.space => (f.val.base x : C.top.space)) from
      f.val.base.hom.continuous) g.val.base.hom.continuous)
  exact fun x => c (d x)

end Chart

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
