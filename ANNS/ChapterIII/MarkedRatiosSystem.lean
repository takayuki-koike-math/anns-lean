module

public import ANNS.ChapterIII.MarkedRatiosPivot

/-! # ANNS III.2.71–72. Simultaneous correction of the ratios, uniqueness and functoriality. -/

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

/-- The coordinates u in a blowup chart project to v, with ratios in the
specified positions and one distinguished exceptional coordinate. -/
structure RatioSystem {B : Type} [Mul B] (p : ι) (G : Set ι) (u v : ι → B) : Prop where
  key : p ∉ G
  ratio : ∀ i ∈ G, v i = u p * u i
  fixed : ∀ i ∉ G, v i = u i

namespace RatioSystem

variable {G : Set ι} {u v u' v' : ι → O}

omit [IsLocalRing O] in
theorem unique (a : RatioSystem p G u v) (b : RatioSystem p G u' v)
    (w : u p ∈ nonZeroDivisors O) : u = u' := by
  have e := (a.fixed p a.key).symm.trans (b.fixed p b.key)
  funext i
  by_cases h : i ∈ G
  · apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp w).1
    rw [mul_sub,← a.ratio i h,e,← b.ratio i h,sub_self]
  exact (a.fixed i h).symm.trans (b.fixed i h)

omit [IsLocalRing O] in
theorem map {B : Type} [CommRing B] (a : RatioSystem p G u v) (f : O →+* B) :
    RatioSystem p G (f ∘ u) (f ∘ v) := by
  refine ⟨a.key,fun i hi => ?_,fun i hi => congrArg f (a.fixed i hi)⟩
  exact (congrArg f (a.ratio i hi)).trans (map_mul f _ _)

theorem correct (a : RatioSystem p G u v) (h : J₀ ≤ maximalIdeal O)
    (e : ∀ i, v i - v' i ∈ Ideal.span {u p} * J₀) :
    ∃ w, RatioSystem p G w v' ∧ ∀ i, u i - w i ∈ J₀ := by
  have hp := e p
  rw [a.fixed p a.key] at hp
  have z (i : ι) : ∃ t, (i ∈ G → v' i = v' p * t) ∧
      (i ∉ G → v' i = t) ∧ u i - t ∈ J₀ := by
    by_cases v₀ : i ∈ G
    · have b := e i
      rw [a.ratio i v₀] at b
      obtain ⟨t,q,r⟩ := correct_ratio h hp b
      exact ⟨t,fun _ => q,fun d => (d v₀).elim,r⟩
    refine ⟨v' i,fun d => (v₀ d).elim,fun _ => rfl,?_⟩
    rw [← a.fixed i v₀]
    exact Ideal.mul_le_right (e i)
  choose w hw using z
  have t : v' p = w p := (hw p).2.1 a.key
  exact ⟨w,⟨a.key,fun i hi => by rw [← t]; exact (hw i).1 hi,
    fun i hi => (hw i).2.1 hi⟩,fun i => (hw i).2.2⟩

end RatioSystem

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
