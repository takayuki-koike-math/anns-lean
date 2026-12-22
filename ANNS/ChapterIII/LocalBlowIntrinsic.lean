module

public import ANNS.ChapterIII.LocalBlowParts

/-! # ANNS III.2.71–72. Only the singular locus of the next center has to be prepared -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1330000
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
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing
open Depth
variable {C : Set R.space} {x : R.space} {y : T.space}

open Branches IdentityGluing.Neighbourhoods

attribute [local instance] Piece.immersion Piece.fin

/-- At a point admitting a presentation the test by iterated singular
sets is exact in the original, possibly much larger, ambient space. -/
theorem mem_iterSing (h : IsComplexSpace R) (hr : Reduced R)
    (v : LocalPresentation R x) :
    x ∈ iterSing R n ↔ n+2 ≤ Depth.count R x := by
  obtain ⟨a,p,rfl⟩ := piece_of_presentation h hr v
  rw [count_open a.enter h a.space]
  exact Set.ext_iff.mp (iterSing_on h a.enter (nc_union a.good a.parts) n) p

theorem NCOff.iter_subset (a : NCOff R W n) (h : IsComplexSpace R) (hr : Reduced R) :
    iterSing R n ⊆ W := by
  intro x hx
  by_contra e
  obtain ⟨v,b⟩ := a x (iterSing_sub h n hx) e
  have := (mem_iterSing h hr v).mp hx
  omega

theorem NCOff.outside_bound (a : NCOff R W n)
    (h : IsComplexSpace R) (hr : Reduced R) :
    Wᶜ ⊆ (boundedPart h hr (n+1) : Set R.space) := by
  intro x hx
  by_cases t : x ∈ singular R
  · exact a x t hx
  have g := presentation_regular (show x ∈ regular R from not_not.mp t)
  have b : ¬ 2 ≤ Depth.count R x :=
    fun u => t ((mem_iterSing (n := 0) h hr g).mpr u)
  exact ⟨g,show Depth.count R x ≤ n+1 by omega⟩

/-- Only the singularities of the next center need to be prepared. -/
theorem smooth_outside_next (h : IsComplexSpace R) (n : ℕ) :
    SmoothOutside R (iterSing R n) (iterSing R (n+1)) := by
  intro x hx v
  rw [iterSing,parts (iterSing_analytic h n)] at v
  exact SmoothLocus.regularPart_iff.mp (Classical.byContradiction fun e => v ⟨hx,e⟩)

theorem lower_bounded (p : Over π (iterSing R (n+1)))
    (s : Stage ψ (strict π (iterSing R (n+1)) (iterSing R n))) :
    NCOff N ((ψ ≫ π).val.base ⁻¹'
      (boundedPart p.target p.targetReduced (n+2) : Set R.space)ᶜ) n := by
  let U := boundedPart p.target p.targetReduced (n+2)
  let i := inclusion G (preOpen π U)
  have good (x : (G.restrict (preOpen π U)).space) :
      LocalPresentation R ((i ≫ π).val.base x) ∧ Depth.count R ((i ≫ π).val.base x) ≤ n+2 :=
    x.property
  have l (x) : (i ≫ π).val.base x ∉ iterSing R (n+1) := by
    obtain ⟨g,b⟩ := good x
    rw [mem_iterSing p.target p.targetReduced g]
    omega
  let _ := p.away.test i l
  have g := space_out (i ≫ π) p.target
  have k : NC (G.restrict (preOpen π U)) := by
    apply (LocalCrossing.open_iff p.target p.targetReduced (i ≫ π)).mpr
    rintro _ ⟨y,rfl⟩
    exact (good y).1
  have v : Bounded (G.restrict (preOpen π U)) (n+2) := by
    intro y
    rw [← count_open (i ≫ π) p.target g]
    exact (good y).2
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i ψ
  have d := universal_stage D s.over s.smooth (RegularCenter.universal s)
  rw [strict_off (iterSing_analytic p.target n) i l,iterSing_on p.target (i ≫ π) k] at d
  obtain ⟨t,b⟩ := k.drop v (by omega) d
  apply NCOff.of_open s.over.source s.over.sourceReduced D.lift _ t b
  intro y hy
  exact D.above ⟨⟨ψ.val.base y,not_not.mp hy⟩,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
