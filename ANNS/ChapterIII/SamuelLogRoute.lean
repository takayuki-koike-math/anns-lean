module

public import ANNS.ChapterIII.SamuelLogStage

/-! # ANNS III.2.71–72. Logarithmic transport through successive blowups and restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

variable {t : Route q k}

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {J₀ : DefiningIdeal T}
open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion

theorem route_lift (r : Route π k) (h : IsComplexManifold R) (y : T.space) :
    HasLiftAt π (r.exceptionalProduct h).ideal y := by
  induction r with
  | chart i =>
    refine ⟨1,?_,log_equiv (openStalk i y) (compatible i y)⟩
    rw [Route.exceptional_chart,Ideal.span_singleton_one]
    exact (FiniteIdeal.one_at y).trans Ideal.one_eq_top
  | blow b => exact stage_lift h b y
  | @comp R T S π ρ k d r s ih il =>
    obtain ⟨a,e,u⟩ := ih h (ρ.val.base y)
    obtain ⟨c,b,v⟩ := il (r.manifold h) y
    have g : ((r.comp s).exceptionalProduct h).ideal.atPoint y =
        Ideal.span {Pullback.sharp ρ y a * c} := by
      change ((r.comp s).exceptionalProduct h).atPoint y = _
      rw [Route.exceptional_comp,FiniteIdeal.mul_at,FiniteIdeal.pull_at]
      change Ideal.map _ ((r.exceptionalProduct h).ideal.atPoint _) *
        (s.exceptionalProduct (r.manifold h)).ideal.atPoint _ = _
      rw [e,b,Ideal.map_span,image_singleton,Ideal.span_singleton_mul_span_singleton]
    refine ⟨_,g,?_⟩
    have l := generator_regular ((r.comp s).exceptional_line h) g
    rw [sharp_comp]
    exact log_comp u v (mul_mem_nonZeroDivisors.mp l).1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
