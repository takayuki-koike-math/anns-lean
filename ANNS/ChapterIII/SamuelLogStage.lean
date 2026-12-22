module

public import ANNS.ChapterIII.SamuelLogDescend

/-! # ANNS III.2.71–72. Logarithmic lifts on every smooth blowup -/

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

theorem stage_lift (h : IsComplexManifold R) (b : Stage π Z) (y : T.space) :
    HasLiftAt π (exceptional π Z) y := by
  by_cases hy : π.val.base y ∈ Z
  · obtain ⟨m,n,⟨a⟩⟩ := Adapted.form h b.smooth b.over.downstairs hy
    obtain ⟨c⟩ := panel_at a (RegularCenter.universal b) (y := y) rfl
    have l : HasLiftAt c.down (extendIdeal c.map (exceptional π Z)) c.p := by
      refine ⟨variableGerm c.p c.key,?_,panel_lift c c.p⟩
      rw [exceptional_reduced b h]
      exact c.factor_exceptional c.p
    have q := l.post a.map
    rw [← c.comm] at q
    have e := q.descend (exceptional_invertible b)
    rwa [c.here] at e
  let e := RingEquiv.ofBijective (Pullback.sharp π y) (b.over.away.stalk hy)
  refine ⟨1,?_,log_equiv e (compatible π y)⟩
  rw [(exceptional π Z).off_support (by rw [exceptional_support b]; exact hy),
    Ideal.span_singleton_one]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
