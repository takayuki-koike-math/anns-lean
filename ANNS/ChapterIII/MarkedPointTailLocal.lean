module

public import ANNS.ChapterIII.MarkedPointTailReduction

/-! # ANNS III.2.71–72. Open neighborhoods where contact reduction reaches a surface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

variable {t : Route q k} {H : FiniteIdeal L}

def reductionRegion (A : FiniteIdeal R) (n : ℕ) : Set R.space :=
  {x | ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    x ∈ range i.val.base ∧ ContactReduction (A.pull i) n}

theorem reduction_open (A : FiniteIdeal R) (n : ℕ) :
    IsOpen (reductionRegion A n) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨T,i,hi,v,a⟩
  exact mem_of_superset ((embedding i).isOpen_range.mem_nhds v)
    fun y hy => ⟨T,i,hi,hy,a⟩

theorem reduction_regular (A : FiniteIdeal R) (n : ℕ) :
    reductionRegion A n ⊆ regularRegion A n := by
  rintro x ⟨T,i,hi,v,a⟩
  exact ⟨T,i,hi,v,a.result.1⟩

theorem ContactReduction.smaller (i : S ⟶ R) (j : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (h : ContactReduction (A.pull i) n)
    (u : range j.val.base ⊆ range i.val.base) : ContactReduction (A.pull j) n := by
  obtain ⟨b,hb,e⟩ := sub_open j i u
  rw [← e,FiniteIdeal.pull_comp]
  exact h.pull b

theorem reduction_pull (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    reductionRegion (A.pull i) n = i.val.base ⁻¹' reductionRegion A n := by
  apply Subset.antisymm
  · rintro y ⟨T,j,hj,⟨z,rfl⟩,h⟩
    exact ⟨T,j ≫ i,comp_open j i,⟨z,rfl⟩,by rwa [FiniteIdeal.pull_comp]⟩
  rintro y ⟨T,j,hj,hy,h⟩
  let U := OpenLift.image j
  let V : Opens S.space := ⟨_,U.isOpen.preimage i.val.base.hom.continuous⟩
  let l := inclusion S V
  let _ := comp_open l i
  refine ⟨_,l,OpenLift.incl_open _ _,⟨⟨y,hy⟩,rfl⟩,?_⟩
  rw [← FiniteIdeal.pull_comp]
  apply h.smaller j (l ≫ i)
  rintro _ ⟨z,rfl⟩
  exact z.property

theorem CoefficientTransform.reduction_at (c : CoefficientTransform A n M C) (p : M.ideal.base)
    (h : p ∈ reductionRegion (C.pull M.ideal.inclusionMap) (factorial (n+1))) :
    p.val ∈ reductionRegion A (n+1) := by
  obtain ⟨T,j,hj,hp,a⟩ := h
  obtain ⟨U,v,e⟩ := M.extend_window (K := {p.val}) (OpenLift.image j) (by
    intro b hb
    have r : b = p := Subtype.ext hb
    exact r.symm ▸ hp)
  let i := inclusion R U
  refine ⟨_,i,OpenLift.incl_open _ _,⟨⟨p.val,v (mem_singleton _)⟩,rfl⟩,.step (c.restrict i) ?_⟩
  obtain ⟨l,hl,t,w⟩ := M.slice C i
  rw [w]
  apply a.smaller j l
  rintro _ ⟨b,rfl⟩
  apply e
  change (l ≫ M.ideal.inclusionMap).val.base b ∈ (U : Set R.space)
  rw [t]
  exact ((M.pull i).ideal.inclusionMap.val.base b).property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
