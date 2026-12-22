module

public import ANNS.ChapterIII.LocalBlowTransverse

/-! # ANNS III.2.71–72. A single proper smoothing of the surface with unbounded contacts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1520000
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
open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {c : T ⟶ S} {y : T.space}
variable {D : ι → Set R.space} {a : Finset ι}
variable {s : Finset (Fin n)} {f : H n → H n}
open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ} {z : H 3} {p : (surface φ).space}

theorem transverse_range (u : ∀ t, AnalyticAt ℂ φ t) (x : H 3) :
    x ∈ range (position φ).val.base ↔
      ∃ i ∈ ({1,2} : Finset (Fin 3)), transverseMap φ x i = 0 := by
  have e : range (position φ).val.base = locus φ :=
    (DefiningIdeal.inclusion_range _).trans (support_vanishing (locus_analytic u))
  rw [e]
  change (x 2 = 0 ∨ x 2 = eqn φ (foot x)) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (a|b)
    · exact ⟨1,Or.inl rfl,a⟩
    exact ⟨2,Or.inr rfl,sub_eq_zero.mpr b⟩
  rintro ⟨i,hi,h⟩
  rcases hi with rfl|rfl
  · exact Or.inl h
  exact Or.inr (sub_eq_zero.mp h)

theorem surface_double (u : ∀ t, AnalyticAt ℂ φ t) :
    DoubleOutside (surface φ) (exceptional φ) := by
  intro p hp e
  have v : point p 1 ≠ 0 := fun a => e ⟨hp,a⟩
  have b := inverse_bound (i := position φ) (y := p) (z := point p)
    (surface_complex u) (surface_reduced u)
    (vanishing (Sheets.affine 3) (locus φ)).presentation rfl
    (transverse_analytic u _) (transverse_bijective u v)
    (Eventually.of_forall (transverse_range u))
  exact ⟨b.1,b.2.trans (by decide)⟩

theorem surface_smoothing (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    ∃ (Q : LocRingSpC) (f : Q ⟶ surface φ), Smoothing f :=
  (surface_double u).thin u (exceptional_thin u e)

theorem singular_connected (u : ∀ t, AnalyticAt ℂ φ t) :
    IsConnected (singular (surface φ)) := by
  rw [← Sheets.image u]
  exact isConnected_range (Sheets.continuous u)

theorem singular_noncompact (u : ∀ t, AnalyticAt ℂ φ t) :
    ¬ IsCompact (singular (surface φ)) := by
  intro h
  rw [← Sheets.image u] at h
  have t := (Sheets.proper u).isCompact_preimage h
  rw [preimage_range] at t
  exact noncompact_univ ℂ t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
