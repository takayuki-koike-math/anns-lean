module

public import ANNS.ChapterIII.MarkedLiftChangeBoundary

/-! # ANNS III.2.71–72. Controlled transforms agree after cancellation, and the two base changes can be made on the same space. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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
attribute [local instance] EquationChange.lOpen EquationChange.rOpen

theorem same_control (h : IsComplexManifold R) (b : Stage π Z)
    [LocallyRingedSpace.IsOpenImmersion f.val]
    [LocallyRingedSpace.IsOpenImmersion f'.val]
    (v : (f ≫ π).val.base ⁻¹' Z = (f' ≫ π).val.base ⁻¹' Z)
    (a : AlongCenter A.ideal Z n) (a' : AlongCenter B.ideal Z n)
    (w : A.pull (f ≫ π) = B.pull (f' ≫ π)) :
    (A.up b a).pull f = (B.up b a').pull f' := by
  rw [FiniteIdeal.pull_comp,FiniteIdeal.pull_comp,
    (Route.blow_follow b a).total h,(Route.blow_follow b a').total h,
    FiniteIdeal.pull_mul,FiniteIdeal.pull_mul,FiniteIdeal.pull_pow,FiniteIdeal.pull_pow,
    same_exceptional h b v] at w
  exact FiniteIdeal.cancel (FiniteIdeal.pow_invertible
    (invertible_pull f' ((Route.blow b).exceptional_line h)) n) w

theorem common_squares (b : Stage π Z) (i j : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (v : i.val.base ⁻¹' Z = j.val.base ⁻¹' Z) :
    ∃ (L : LocRingSpC) (q : L ⟶ S), Nonempty (Square i q π) ∧ Nonempty (Square j q π) := by
  obtain ⟨L,q,⟨D⟩⟩ := inverse_image i π
  have hq : BlowsUp (extendIdeal j (vanishing R Z)) q := by
    rw [IdentityGluing.vanishing_pull,← v]
    exact RegularCenter.universal (stage_pull D b)
  exact ⟨L,q,⟨D⟩,RegularCenter.comparison (RegularCenter.universal b) j hq⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
