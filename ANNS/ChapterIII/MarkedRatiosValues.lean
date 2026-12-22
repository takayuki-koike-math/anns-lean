module

public import ANNS.ChapterIII.MarkedRatiosSystem

/-! # ANNS III.2.71–72. Passage from affine ratios in local rings to relations between coordinate values. -/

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

variable {G : Set ι} {u v : ι → LocalRing R x}

theorem RatioSystem.values [Finite ι] (a : RatioSystem p G u v) :
    ∀ᶠ z in 𝓝 x, RatioSystem p G (fun i => valueNear (u i) z)
      (fun i => valueNear (v i) z) := by
  filter_upwards [eventually_all.mpr (fun i => valueNear_mul (u p) (u i))] with z hz
  exact ⟨a.key,fun i hi => by rw [a.ratio i hi]; exact hz i,
    fun i hi => by rw [a.fixed i hi]⟩

omit [IsLocalRing O] in
theorem RatioSystem.project {G : Set ι} {w s t : ι → O} (a : RatioSystem p G w s)
    (b : RatioSystem p G w t) : s = t := by
  funext i
  by_cases e : i ∈ G
  · rw [a.ratio i e,b.ratio i e]
  rw [a.fixed i e,b.fixed i e]

theorem RatioSystem.compare {u' v' : ι → LocalRing R x}
    (a : RatioSystem p G u v) (b : RatioSystem p G u' v')
    {J₀ : Ideal (LocalRing R x)}
    (h : J₀ ≤ maximalIdeal (LocalRing R x))
    (w : u' p ∈ nonZeroDivisors (LocalRing R x))
    (e : ∀ i, v i - v' i ∈ Ideal.span {u p} * J₀) :
    ∀ i, u i - u' i ∈ J₀ := by
  obtain ⟨t,hz,ht⟩ := a.correct h e
  rw [b.unique hz w]
  exact ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
