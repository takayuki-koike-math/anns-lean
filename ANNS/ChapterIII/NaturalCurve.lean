module

public import ANNS.ChapterIII.NaturalSurface
public import ANNS.ChapterIII.SquareFibres
public import ANNS.ChapterIII.PlaneAccumulation

/-! # ANNS III.2.71–72. A proper parametrization of the singular curve -/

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

def curve (φ : ℂ → ℂ) (w : ℂ) : H 3 := triple (w^2) (w * φ (w^2)) 0

theorem curve_analytic (u : ∀ x, AnalyticAt ℂ φ x) (w : ℂ) :
    AnalyticAt ℂ (curve φ) w :=
  triple_analytic (analyticAt_id.pow 2)
    (analyticAt_id.mul ((u _).comp (analyticAt_id.pow 2))) analyticAt_const

def ambient (u : ∀ x, AnalyticAt ℂ φ x) : Atlas.line.object ⟶ affine 3 :=
  Atlas.morphism (A := Atlas.line) (B := Atlas.plain 3) (F := curve φ)
    (fun w => regular_plain.mpr ((line_good.mpr analyticAt_id).postcomp (curve_analytic u w)))

theorem curve_mem (φ : ℂ → ℂ) (w : ℂ) : curve φ w ∈ locus φ :=
  Or.inl (show curve φ w ∈ sheet 0 from rfl)

def param (u : ∀ x, AnalyticAt ℂ φ x) : Atlas.line.object ⟶ surface φ :=
  into (example_2_31_i Atlas.line.manifold) (Components.manifold_reduced Atlas.line.manifold)
    (ambient u) (R := affine 3) (A := locus φ) (curve_mem φ)

def ν (u : ∀ x, AnalyticAt ℂ φ x) (w : ℂ) : (surface φ).space := (param u).val.base w

theorem value (u : ∀ x, AnalyticAt ℂ φ x) (w : ℂ) : point (ν u w) = curve φ w :=
  into_base (example_2_31_i Atlas.line.manifold) (Components.manifold_reduced Atlas.line.manifold)
    (ambient u) (R := affine 3) (A := locus φ) (curve_mem φ) w

theorem continuous (u : ∀ x, AnalyticAt ℂ φ x) : Continuous (ν u) :=
  (param u).val.base.hom.continuous

theorem proper (u : ∀ x, AnalyticAt ℂ φ x) : IsProperMap (ν u) := by
  let := (surface_complex u).hausdorff
  have h : Continuous (fun z : (surface φ).space => point z 0) :=
    (continuous_apply (0 : Fin 3)).comp point_cont
  apply isProperMap_of_comp_of_t2 (continuous u) h
  convert Ramification.Square.proper using 1
  funext w
  rw [Function.comp_apply,value]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
