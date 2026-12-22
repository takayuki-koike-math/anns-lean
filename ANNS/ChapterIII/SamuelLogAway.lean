module

public import ANNS.ChapterIII.SamuelLogRoute

/-! # ANNS III.2.71–72. Stalk isomorphisms away from all exceptional sets -/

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

theorem route_outside (r : Route π k) (h : IsComplexManifold R) (y : T.space)
    (v : y ∉ (r.exceptionalProduct h).ideal.support) :
    Function.Bijective (Pullback.sharp π y) := by
  induction r with
  | chart i => exact (openStalk i y).bijective
  | blow b =>
    rw [Route.exceptional_blow,exceptional_support b] at v
    exact b.over.away.stalk v
  | @comp R T S π ρ k d r s ih il =>
    rw [Route.exceptional_comp,FiniteIdeal.support_mul,FiniteIdeal.support_pull,mem_union,
      not_or] at v
    rw [sharp_comp]
    exact (il (r.manifold h) y v.2).comp (ih h (ρ.val.base y) v.1)

theorem profile_outside (h : IsComplexManifold R)
    (a : StrictData (A.pull π) D (r.exceptionalProduct h))
    (v : y ∉ (r.exceptionalProduct h).ideal.support) :
    ranks D y = ranks A (π.val.base y) := by
  let _ := ((corollary_2_5 h).2 (π.val.base y)).1
  have g := r.manifold h
  let _ := ((corollary_2_5 g).2 y).1
  obtain ⟨d,⟨w⟩⟩ := maximal_frame g y
  let w₁ : Samuel.Axes (constants T y) (Fin d) := ⟨w,complex_residue _ _⟩
  let e := RingEquiv.ofBijective (Pullback.sharp π y) (route_outside r h y v)
  exact profile_congr (e := e) w₁ (compatible π y) _
    ((A.pull_at π y).symm.trans (a.outside _ v).symm)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
