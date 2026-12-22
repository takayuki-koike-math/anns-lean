module

public import ANNS.ChapterIII.LocalBlowComponents
public import ANNS.ChapterIII.NaturalScattered

/-! # ANNS III.2.71–72. Discrete exceptional sets and proper analytic subsets of the singular curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1190000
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
open NaturalTower Branches
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {φ : ℂ → ℂ} {z : H 3} {p : (Sheets.surface φ).space}
variable {D : Set (Sheets.surface φ).space}

/-- The exceptional set need only have no accumulation points, including
at points of the ambient space outside the set. -/
theorem analytic_scattered (h : IsComplexSpace R) (s : Scattered R W) :
    AnalyticSubset R W := by
  apply analytic_all.mpr
  intro x
  have e : setGerm R x W = setGerm R x (W ∩ {x}) := by
    apply setGerm_eq.mpr
    filter_upwards [s x] with y hy
    exact ⟨fun a => ⟨a,hy a⟩,fun a => a.1⟩
  rw [e]
  exact analytic_germ (finite_analytic h ((finite_singleton x).subset inter_subset_right)) x

theorem Split.of_scattered (h : IsComplexSpace R) (s : Scattered R W) : Split R W := by
  refine Split.of_partition h (analytic_closed (analytic_scattered h s))
    (fun i : W => {i.val}) (fun _ => isCompact_singleton)
    (fun i => singleton_subset_iff.mpr i.property) ?_ ?_ (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
  · intro i
    apply analytic_closed (R := R)
    apply analytic_scattered h
    intro x
    filter_upwards [s x] with y hy
    exact fun a => hy a.1
  intro i j ne
  exact disjoint_singleton.mpr (Subtype.val_injective.ne ne)

theorem DoubleOutside.scattered (a : DoubleOutside R W) (h : IsComplexSpace R)
    (hr : Reduced R) (s : Scattered R W) (c : W ⊆ singular R) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ R), Smoothing f :=
  a.smoothing h hr (analytic_scattered h s) c (Split.of_scattered h s)

theorem DoubleOutside.thin (a : DoubleOutside (Sheets.surface φ) D)
    (u : ∀ t, AnalyticAt ℂ φ t) (d : Thin (Sheets.surface φ) D) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ Sheets.surface φ), Smoothing f :=
  a.scattered (Sheets.surface_complex u) (Sheets.surface_reduced u) (Sheets.scattered u d) d.inside

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
