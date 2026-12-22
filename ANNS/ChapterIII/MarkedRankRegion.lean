module

public import ANNS.ChapterIII.MarkedRankSlice

/-! # ANNS III.2.71–72. The open set of maximal-order data with a uniform full-center strategy -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

structure RegularMark (A : FiniteIdeal R) (n : ℕ) : Prop where
  order : MaximalOrder A.ideal n
  termination : FullTermination A n

def regularRegion (A : FiniteIdeal R) (n : ℕ) : Set R.space :=
  {x | ∃ (S : LocRingSpC) (i : S ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ RegularMark (A.pull i) n}

theorem RegularMark.pull (h : RegularMark A n) (g : IsComplexManifold R) (hn : 0 < n)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    RegularMark (A.pull i) n :=
  ⟨h.order.pull i,h.termination.pull g hn (h.order.dense g A.finite) i⟩

theorem RegularMark.smaller (i : S ⟶ R) (j : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (g : IsComplexManifold R) (hn : 0 < n) (h : RegularMark (A.pull i) n)
    (u : range j.val.base ⊆ range i.val.base) : RegularMark (A.pull j) n := by
  obtain ⟨b,hb,e⟩ := sub_open j i u
  rw [← e,FiniteIdeal.pull_comp]
  exact h.pull (OpenRestriction.manifold i g) hn b

theorem regularRegion_open (A : FiniteIdeal R) (n : ℕ) :
    IsOpen (regularRegion A n) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨S,i,hi,w,h⟩
  exact mem_of_superset ((embedding i).isOpen_range.mem_nhds w)
    fun y hy => ⟨S,i,hi,hy,h⟩

theorem regularRegion_image (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : S.space} (h : y ∈ regularRegion (A.pull i) n) :
    i.val.base y ∈ regularRegion A n := by
  obtain ⟨T,j,hj,⟨z,rfl⟩,h⟩ := h
  exact ⟨T,j ≫ i,comp_open j i,⟨z,rfl⟩,by rwa [FiniteIdeal.pull_comp]⟩

theorem regularRegion_pull (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (hn : 0 < n) :
    regularRegion (A.pull i) n = i.val.base ⁻¹' regularRegion A n := by
  refine Subset.antisymm (fun _ h => regularRegion_image i h) ?_
  rintro y ⟨T,j,hj,hy,h⟩
  let U := OpenLift.image j
  let V : Opens S.space := ⟨_,U.isOpen.preimage i.val.base.hom.continuous⟩
  let l := inclusion S V
  let _ := comp_open l i
  refine ⟨_,l,OpenLift.incl_open _ _,⟨⟨y,hy⟩,rfl⟩,?_⟩
  rw [← FiniteIdeal.pull_comp]
  apply h.smaller j (l ≫ i) g hn
  rintro _ ⟨z,rfl⟩
  exact z.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
