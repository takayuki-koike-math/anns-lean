module

public import ANNS.ChapterIII.LocalBlowNoncompact

/-! # ANNS III.2.71–72. Cutting a center by an analytic subset with a local branch bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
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
variable {Y H : Set R.space}

/-- A closed analytic set selecting part of the space. Away from W it
contains a neighborhood of each of its points, with at most n+1 local
branches at each selected point. It need not be open along W. -/
structure Label (R : LocRingSpC) (W Y : Set R.space) (n : ℕ) : Prop where
  analytic : AnalyticSubset R Y
  inside : ∀ x ∈ Y, x ∉ W → x ∈ interior Y
  good : ∀ x ∈ Y, x ∉ W → LocalPresentation R x ∧ Depth.count R x ≤ n+1

namespace Label

theorem of_off (h : IsComplexSpace R) (hr : Reduced R) (u : AnalyticSubset R Y)
    (l : ∀ x ∈ Y, x ∉ W → x ∈ interior Y) (v : NCOff R (W ∪ Yᶜ) n) :
    Label R W Y n :=
  ⟨u,l,fun _ hx e => v.outside_bound h hr (fun p => p.elim e (fun b => b hx))⟩

theorem zero (a : Label R W Y 0) (h : IsComplexSpace R) (hr : Reduced R)
    (b : x ∈ singular R) (c : x ∈ Y) : x ∈ W := by
  by_contra e
  obtain ⟨p,k⟩ := a.good x c e
  have := (mem_iterSing (n := 0) h hr p).mp b
  omega

theorem center (a : Label R W Y (n+1)) (h : IsComplexSpace R) :
    AnalyticSubset R (Y ∩ iterSing R n) :=
  Marked.Samuel.analytic_pair h a.analytic (iterSing_analytic h n)

theorem cut_smooth (h : IsComplexSpace R) (hr : Reduced R)
    (v : x ∈ interior Y) (p : LocalPresentation R x) (b : Depth.count R x ≤ n+2)
    (l : x ∈ iterSing R n) : ∃ k, SmoothLocus.At R (Y ∩ iterSing R n) x k := by
  have z : x ∉ iterSing R (n+1) := by
    rw [mem_iterSing h hr p]
    omega
  obtain ⟨k,t⟩ := smooth_outside_next h n x l z
  have q : ∀ᶠ y in 𝓝 x, y ∈ Y ∩ iterSing R n ↔ y ∈ iterSing R n := by
    filter_upwards [mem_interior_iff_mem_nhds.mp v] with y hy
    exact ⟨fun g => g.2,fun g => ⟨hy,g⟩⟩
  exact ⟨k,(SmoothLocus.congr q).mpr t⟩

theorem bad_subset (a : Label R W Y (n+1)) (h : IsComplexSpace R) (hr : Reduced R) :
    singularPart R (Y ∩ iterSing R n) ⊆ W := by
  rw [parts (a.center h)]
  rintro x ⟨⟨u,t⟩,q⟩
  by_contra e
  obtain ⟨p,b⟩ := a.good x u e
  exact q (SmoothLocus.regularPart_iff.mpr (cut_smooth h hr (a.inside x u e) p b t))

end Label

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
