module

public import ANNS.ChapterIII.MarkedNearbyWindow
public import ANNS.ChapterIII.MonomialExchangeStage

/-! # ANNS III.2.71–72. Giving two regular parameters the same complementary coordinates. -/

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

/-- Choose one common complement to the two prescribed parameters. -/
theorem common_complement (s : Fin d → O) (k : Fin d)
    (v : maximalIdeal O = Ideal.span (range s))
    (z : z₀ ∈ maximalIdeal O) (hz : z₀ ∉ J₀ ⊔ maximalIdeal O ^ 2) :
    ∃ t : Fin d → O, t k = s k ∧
      (∀ i, s i ∈ J₀ → t i = s i) ∧
      maximalIdeal O = Ideal.span (range t) ∧
      maximalIdeal O = Ideal.span (range (Function.update t k z₀)) := by
  have y (i) : s i ∈ maximalIdeal O := v.ge (Ideal.subset_span (mem_range_self i))
  obtain ⟨j,hj,solve⟩ := normal_generator s y (v.le z) hz
  by_cases e : k = j
  · subst j
    exact ⟨s,rfl,fun _ _ => rfl,v,v.trans (exchange_span s k (v.le z) solve)⟩
  let t := Function.update s j (s k + z₀)
  have a : t k = s k := Function.update_of_ne e _ _
  have b : maximalIdeal O = Ideal.span (range t) := by
    refine v.trans (exchange_span s j (v.le ((maximalIdeal O).add_mem (y k) z)) ?_)
    intro I w f
    apply solve I _ f
    simpa only [add_sub_cancel_left] using I.sub_mem w (f _ e)
  refine ⟨t,a,fun i u => Function.update_of_ne (fun h : i = j => hj (h ▸ u)) _ _,b,?_⟩
  refine b.trans (exchange_span t k (b.le z) ?_)
  intro I w f
  have h : s k + z₀ ∈ I := by
    simpa only [t,Function.update_self] using f j (Ne.symm e)
  rw [a]
  simpa only [add_sub_cancel_right] using I.sub_mem h w

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
