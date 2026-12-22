module

public import ANNS.ChapterIII.MarkedContactDensity

/-! # ANNS III.2.71–72. Local maximal contact with either a full hypersurface or a dense complement -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {W : Set M.ideal.object.space}
variable {K : Set R.space}
open Dimension

structure ContactChart (A : FiniteIdeal R) (n : ℕ) (M C : FiniteIdeal R) : Prop where
  data : CoefficientTransform A n M C
  cases : M.ideal.support ⊆ locus A.ideal (n+1) ∨
    Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ

theorem CoefficientTransform.chart (c : CoefficientTransform A n M C) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧
      ContactChart (A.pull (inclusion R U)) n (M.pull (inclusion R U)) (C.pull (inclusion R U)) := by
  let Z := locus A.ideal (n+1)
  let W := interior (M.ideal.inclusionMap.val.base ⁻¹' Z)
  let F := M.ideal.inclusionMap.val.base '' W
  have v : IsClopen W := open_part c.space (analytic_preimage
    (analytic_locus c.manifold A.finite (n+1)) M.ideal.inclusionMap)
  have hF : IsClosed F := M.ideal.presentation.closed.isClosedMap _ v.isClosed
  have e : F ⊆ Z := (image_mono interior_subset).trans (image_preimage_subset _ _)
  by_cases hx : x ∈ F
  · let U : Opens R.space := ⟨_,(closed_remainder M v.isOpen).isOpen_compl⟩
    let i := inclusion R U
    refine ⟨U,fun he => he.2 hx,c.restrict i,Or.inl ?_⟩
    rw [A.locus_pull]
    intro y hy
    have j : i.val.base y ∈ M.ideal.support := (extend_support i M.ideal).le hy
    exact e (Classical.byContradiction fun h => y.property ⟨j,h⟩)
  let U : Opens R.space := ⟨_,hF.isOpen_compl⟩
  refine ⟨U,hx,c.restrict _,Or.inr (c.thin_on _ ?_)⟩
  rintro _ ⟨y,rfl⟩ hy
  exact outside_open_part M Z ⟨hy,y.property⟩

theorem contact_chart (g : IsComplexManifold R)
    (o : SurfaceDescent.HasOrder (A.atPoint x) (n+1)) :
    ∃ (T : LocRingSpC) (i : T ⟶ R) (_hi : LocallyRingedSpace.IsOpenImmersion i.val)
      (y : T.space) (N E : FiniteIdeal T), i.val.base y = x ∧ ContactChart (A.pull i) n N E := by
  have o' : SurfaceDescent.HasOrder (A.atPoint x) (1+n) := Nat.add_comm n 1 ▸ o
  obtain ⟨T,i,hi,N,y,hy,w,_⟩ := local_contact g (A := A) (x := x) (n := n) o'
  obtain ⟨U,t,h⟩ := (CoefficientTransform.start w).chart y
  let j := inclusion T U
  rw [← A.pull_comp] at h
  exact ⟨_,j ≫ i,comp_open _ _,⟨y,t⟩,_,_,hy,h⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
