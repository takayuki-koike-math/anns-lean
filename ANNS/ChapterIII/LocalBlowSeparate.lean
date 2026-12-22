module

public import ANNS.ChapterIII.LocalBlowOutside

/-! # ANNS III.2.71–72. Simultaneous smoothing over compact pieces with no global length bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1435000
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

/-- Smooth the strict transform simultaneously over compact pieces. There
is no bound on the dimensions or on the length required at individual pieces. -/
theorem DisjointPatches.strict_smoothing [Countable ι] (a : DisjointPatches F W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (z : AnalyticSubset R Z) (s : SmoothOutside R Z W) (b : Z ⊆ closure (Z \ W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      Smooth G (strict π W Z) := by
  have v (j : ι) :
      ∃ (Y : LocRingSpC) (f : Y ⟶ F.obj j) (n : ℕ),
        Steps f ((F.proj j).val.base ⁻¹' W) n ∧
        Smooth Y (strict f ((F.proj j).val.base ⁻¹' W) ((F.proj j).val.base ⁻¹' Z)) := by
    let _ := a.opened j
    exact strict_compact (space_out (F.proj j) h) (ReducedFunctions.reduced_open (F.proj j) hr)
      (analytic_preimage w _) (d.preimage (embedding (F.proj j)).isOpenMap) (a.compact j)
      (analytic_preimage z _) (s.pull _) (pull_dense b _)
  choose Y f n p u using v
  obtain ⟨G,π,m,t⟩ := a.squares h hr w d Y f fun j => ⟨n j,p j⟩
  refine ⟨G,π,m,strict_analytic π m.modification.source w z,?_⟩
  intro x hx
  by_cases q : π.val.base x ∈ W
  · obtain ⟨j,y,e⟩ := a.covers _ q
    let _ := a.opened j
    obtain ⟨D⟩ := t j
    obtain ⟨l,rfl⟩ := D.above (x := x) ⟨y,e⟩
    have c := u j
    rw [← Marked.strict_square D W Z] at c
    obtain ⟨k,r⟩ := c.2 l hx
    exact ⟨k,(SmoothLocus.open_iff D.lift _).mpr r⟩
  exact s.transform z m.modification _ hx q

/-- The same procedure applied to all singularities over W directly. -/
theorem DisjointPatches.smoothing [Countable ι] (a : DisjointPatches F W)
    (h : IsComplexSpace R) (hr : Reduced R) (w : AnalyticSubset R W) (d : Dense Wᶜ)
    (u : singular R ⊆ W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧
      IsComplexManifold G := by
  have v (j : ι) :
      ∃ (Y : LocRingSpC) (f : Y ⟶ F.obj j) (n : ℕ),
        Steps f ((F.proj j).val.base ⁻¹' W) n ∧ IsComplexManifold Y := by
    let _ := a.opened j
    have q : singular (F.obj j) ⊆ (F.proj j).val.base ⁻¹' W := by
      rw [← SingularLocus.preimage_open (F.proj j)]
      exact preimage_mono u
    obtain ⟨Y,f,g,_,_,_,⟨n,t⟩,_⟩ := Marked.Samuel.compact_singular_resolution
      (space_out (F.proj j) h) (ReducedFunctions.reduced_open (F.proj j) hr)
      ((a.compact j).of_isClosed_subset (singular_closed _) q)
    exact ⟨Y,f,n,t.enlarge q,g⟩
  choose Y f n p y using v
  obtain ⟨G,π,m,t⟩ := a.squares h hr w d Y f fun j => ⟨n j,p j⟩
  refine ⟨G,π,m,(manifold_iff_nonSingular m.modification.source).mpr ?_⟩
  intro x
  by_cases q : π.val.base x ∈ W
  · obtain ⟨j,z,e⟩ := a.covers _ q
    obtain ⟨D⟩ := t j
    obtain ⟨l,rfl⟩ := D.above (x := x) ⟨z,e⟩
    obtain ⟨k,r⟩ := (y j).chart l
    exact ⟨k,r.open_image D.lift⟩
  exact smooth_preimage m.modification (fun p hp => Classical.byContradiction fun b => hp (u b)) x q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
