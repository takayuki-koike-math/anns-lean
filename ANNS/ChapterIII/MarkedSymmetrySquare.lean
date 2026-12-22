module

public import ANNS.ChapterIII.MarkedSymmetryDefs

/-! # ANNS III.2.71–72. Factoring route maps through the open squares and cancelling a blowup. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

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

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}

/-- A map following a route is uniquely determined by its projection through
one further blowup. Along a route the exceptional ideal stays invertible. -/
theorem Route.cancel_stage (h : IsComplexManifold R) (b : Stage π Z)
    (t : Route f' d) (e : f ≫ π = f' ≫ π) : f = f' := by
  have p := (t.zero ((Route.blow b).exceptionalProduct h)).invertible
    (RegularCenter.manifold h b) ((Route.blow b).exceptional_line h)
  have g : Modules.Invertible (extendIdeal (f' ≫ π) (vanishing R Z)).asModule := by
    rw [extend_comp]
    exact p
  exact ((RegularCenter.universal b).universal (f' ≫ π)
    (example_2_31_i (t.manifold (RegularCenter.manifold h b))) g).unique e rfl

/-- Simultaneous factorization through a common pair of blowup squares. -/
theorem factor_squares {O : LocRingSpC} {u : T ⟶ R} {a : L ⟶ R}
    [LocallyRingedSpace.IsOpenImmersion a.val] {p : S ⟶ L} {q : O ⟶ L}
    (v : Square a q u) (d : f ≫ u = p ≫ a) :
    ∃ t : S ⟶ O, t ≫ v.lift = f ∧ t ≫ q = p := by
  have hr : range f.val.base ⊆ range v.lift.val.base := by
    rintro _ ⟨x,rfl⟩
    exact v.above ⟨p.val.base x,(map_comp _ _ d x).symm⟩
  let t := OpenLift.factor v.lift f hr
  have ht : t ≫ v.lift = f := OpenLift.factor_comp _ _ _
  refine ⟨t,ht,?_⟩
  have := OpenLift.mono a
  apply (cancel_mono a).mp
  rw [Category.assoc,← v.comm,← Category.assoc,ht,d]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
