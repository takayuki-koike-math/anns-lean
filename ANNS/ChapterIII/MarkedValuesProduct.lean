module

public import ANNS.ChapterIII.MarkedValuesRepresent

/-! # ANNS III.2.71–72. Continuity at the base point and multiplication of germs as values on a neighborhood. -/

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
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {u₀ v₀ : LocalRing R x}

theorem valueNear_at (u : LocalRing R x) : valueNear u x = R.germValue x u := by
  let a := representativeAt u
  exact ((valueNear_section _ _ a.germ).self_of_nhds a.here).trans
    (congrArg (R.germValue x) a.germ)

theorem valueNear_continuous (h : IsComplexSpace R) (u : LocalRing R x) :
    ContinuousAt (valueNear u) x := by
  let P := h.patch x
  let a := representativeAt u
  have e : ContinuousAt (ReducedFunctions.eval (R := R) a.sectionOn) (P.i.val.base P.center) :=
    ReducedFunctions.continuous_in_chart P.ideal P.i a.sectionOn P.center
      (by rw [P.atCenter]; exact a.here)
  rw [P.atCenter] at e
  exact e

theorem valueNear_mul (u v : LocalRing R x) :
    ∀ᶠ z in 𝓝 x, valueNear (u * v) z = valueNear u z * valueNear v z := by
  let a := representativeAt u
  let b := representativeAt v
  let W := a.domain ⊓ b.domain
  have hx : x ∈ W := ⟨a.here,b.here⟩
  let s := cut (R := R) (show W ≤ a.domain from inf_le_left) a.sectionOn
  let t := cut (R := R) (show W ≤ b.domain from inf_le_right) b.sectionOn
  have e : germAt R hx s = u := (germ_cut (R := R) inf_le_left hx a.sectionOn).trans a.germ
  have f : germAt R hx t = v := (germ_cut (R := R) inf_le_right hx b.sectionOn).trans b.germ
  have l : germAt R hx (s*t) = u*v := by rw [map_mul,e,f]
  filter_upwards [W.isOpen.mem_nhds hx,valueNear_section hx s e,
    valueNear_section hx t f,valueNear_section hx (s*t) l] with z hz p q r
  rw [p hz,q hz,r hz,map_mul,map_mul]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
