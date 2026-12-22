module

public import ANNS.ChapterIII.NaturalDistinct

/-! # ANNS III.2.71–72. A reduced analytic surface with prescribed self-contact of the singular curve -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

def eqn (φ : ℂ → ℂ) (p : H 2) : ℂ := p 1 ^ 2 - p 0 * φ (p 0) ^ 2

def locus (φ : ℂ → ℂ) : Set (H 3) := sheet 0 ∪ sheet (eqn φ)

abbrev surface (φ : ℂ → ℂ) := subspace (affine 3) (locus φ)

abbrev position (φ : ℂ → ℂ) := emb (affine 3) (locus φ)

def point (p : (surface φ).space) : H 3 := (position φ).val.base p

theorem point_inj : Function.Injective (point (φ := φ)) := fun _ _ e => Subtype.ext e

theorem point_cont : Continuous (point (φ := φ)) :=
  (position φ).val.base.hom.continuous

theorem eqn_analytic (u : ∀ x, AnalyticAt ℂ φ x) (p : H 2) : AnalyticAt ℂ (eqn φ) p :=
  ((projection 1 p).pow 2).sub
    ((projection 0 p).mul (((u _).comp (projection 0 p)).pow 2))

theorem different (φ : ℂ → ℂ) : (0 : H 2 → ℂ) ≠ eqn φ := by
  intro e
  have t := congrFun e (pair 0 1)
  simp [eqn] at t

theorem locus_analytic (u : ∀ x, AnalyticAt ℂ φ x) : AnalyticSubset (affine 3) (locus φ) :=
  analytic_union (sheet_analytic (F := 0) (fun _ => analyticAt_const))
    (sheet_analytic (eqn_analytic u))

theorem surface_complex (u : ∀ x, AnalyticAt ℂ φ x) : IsComplexSpace (surface φ) :=
  (canonical (complex 3) (locus_analytic u)).2.1

theorem surface_reduced (u : ∀ x, AnalyticAt ℂ φ x) : Reduced (surface φ) :=
  (canonical (complex 3) (locus_analytic u)).2.2.1

theorem singular_iff (u : ∀ x, AnalyticAt ℂ φ x) (p : (surface φ).space) :
    p ∈ singular (surface φ) ↔
      point p 2 = 0 ∧ (point p 1)^2 = point p 0 * φ (point p 0)^2 := by
  refine (two_sheets (F := 0) (fun _ => analyticAt_const) (eqn_analytic u) (different φ) p).trans ?_
  change (point p 2 = 0 ∧ point p 2 = (point p 1)^2 - point p 0 * φ (point p 0)^2) ↔ _
  exact and_congr_right fun e => by rw [e,eq_comm,sub_eq_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
