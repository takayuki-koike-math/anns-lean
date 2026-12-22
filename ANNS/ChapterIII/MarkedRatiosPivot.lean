module

public import ANNS.ChapterIII.MarkedValuesOver

/-! # ANNS III.2.71–72. Cancelling the exceptional factor in a change of affine ratios. -/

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

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

variable {r₀ r₁ q₀ u₁ : O}

theorem pivot_unit (v : J₀ ≤ maximalIdeal O)
    (e : r₀ - r₁ ∈ Ideal.span {r₀} * J₀) :
    ∃ c : O, IsUnit c ∧ r₁ = r₀ * c := by
  obtain ⟨a,ha,h⟩ := Ideal.mem_span_singleton_mul.mp e
  refine ⟨1-a,isUnit_one_sub_self_of_mem_nonunits a (v ha),?_⟩
  rw [mul_sub,mul_one,h,sub_sub_cancel]

theorem pivot_span (v : J₀ ≤ maximalIdeal O)
    (e : r₀ - r₁ ∈ Ideal.span {r₀} * J₀) :
    Ideal.span {r₀} = Ideal.span {r₁} := by
  obtain ⟨c,hc,rfl⟩ := pivot_unit v e
  rw [← Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr hc,
    Ideal.mul_top]

theorem correct_ratio (v : J₀ ≤ maximalIdeal O)
    (e : r₀ - r₁ ∈ Ideal.span {r₀} * J₀)
    (u : r₀ * q₀ - u₁ ∈ Ideal.span {r₀} * J₀) :
    ∃ q₁, u₁ = r₁ * q₁ ∧ q₀ - q₁ ∈ J₀ := by
  have a : r₁ * q₀ - u₁ ∈ Ideal.span {r₁} * J₀ := by
    rw [← pivot_span v e,show r₁ * q₀ - u₁ = (r₀ * q₀ - u₁) - (r₀ - r₁) * q₀ by ring]
    exact Ideal.sub_mem _ u (Ideal.mul_mem_right _ _ e)
  obtain ⟨t,ht,he⟩ := Ideal.mem_span_singleton_mul.mp a
  exact ⟨q₀-t,by rw [mul_sub,he,sub_sub_cancel],by rwa [sub_sub_cancel]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
