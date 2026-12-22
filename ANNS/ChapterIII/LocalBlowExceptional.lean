module

public import ANNS.ChapterIII.LocalBlowScattered

/-! # ANNS III.2.71–72. A discrete exceptional set on the two-sheeted counterexample -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 910000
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

open NaturalTower.Sheets

/-- Points of the singular curve where the y-coordinate cannot be used
to check transversality. Some of them can still be ordinary crossings. -/
def exceptional (φ : ℂ → ℂ) : Set (surface φ).space :=
  singular (surface φ) ∩ {p | point p 1 = 0}

theorem exceptional_analytic (u : ∀ t, AnalyticAt ℂ φ t) :
    AnalyticSubset (surface φ) (exceptional φ) := by
  have a : AnalyticSubset (Sheets.affine 3) {z : H 3 | z 1 = 0} := by
    apply analytic_all.mpr
    intro (x : H 3)
    exact of_good_single (L := Atlas.plain 3) (g := fun z => z 1)
      (plain_iff.mpr (Sheets.projection 1 x)) (Eventually.of_forall fun _ => Iff.rfl)
  have h := surface_complex u
  exact analytic_all.mpr fun x => germs_inter h
    (analytic_germ (SingularLocus.analytic h) x)
    (analytic_germ (AnalyticGeometry.analytic_preimage a (position φ)) x)

theorem exceptional_thin (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    Thin (surface φ) (exceptional φ) := by
  refine ⟨exceptional_analytic u,inter_subset_left,?_⟩
  intro all
  have t : ContinuousAt (fun w : ℂ => φ (w^2)) 0 :=
    (u _).continuousAt.comp (continuousAt_id.pow 2)
  have n : ∀ᶠ w in 𝓝 (0 : ℂ), φ (w^2) ≠ 0 := t.eventually_ne (by simp [e])
  obtain ⟨w,a,b⟩ := ((n.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 from self_mem_nhdsWithin)).exists
  have z : point (ν u w) 1 = 0 := (all (on_curve u w)).2
  rw [Sheets.value] at z
  exact mul_ne_zero b a z

theorem exceptional_scattered (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0) :
    Scattered (surface φ) (exceptional φ) :=
  Sheets.scattered u (exceptional_thin u e)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
