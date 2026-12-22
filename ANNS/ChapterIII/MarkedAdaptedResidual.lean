module

public import ANNS.ChapterIII.MarkedAdaptedFactor

/-! # ANNS III.2.71–72. Reducing arbitrary marks to the adapted maximal-order case. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

def AdaptedMaximal (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} {Z : Set R.space} {A : FiniteIdeal R} {n : ℕ} {K : Set R.space},
    Labelled R Z → (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      MaximalOrder A.ideal n → AdaptedResolution Z A n K

namespace AdaptedMaximal

theorem residual (w : AdaptedMaximal δ) (z : Labelled R Z) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : ResidualBound (M*B) n B d)
    (p : Modules.Invertible M.ideal.asModule) (s : M.ideal.support ⊆ Z) :
    AdaptedResolution Z (M*B) n K := by
  induction d generalizing R with
  | zero => exact a.adapted_zero z p s hc hn
  | succ d ih =>
    have g := z.simple.1.1.1
    have hm := Nat.succ_pos d
    have t := w z hd hc (Nat.mul_pos hn hm) (a.maximal g hn hm)
    apply t.bind g z hc (Dominates.mix_left g hn hm)
    intro T π k r D f u y c
    obtain ⟨D',E,b,v,h⟩ := f.residual g hn
    obtain rfl := u.unique b
    obtain ⟨N,t,e,rfl⟩ := a.supported_factor g p s u v
    apply ih y _ c h t e
    intro x
    rw [r.localDim g x]
    exact hd _

theorem bounded (w : AdaptedMaximal δ) (z : Labelled R Z) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : MaximalOrder A.ideal d) :
    AdaptedResolution Z A n K := by
  have b : ResidualBound (1*A) n A d := ResidualBound.start a _ _
  have p := residual w z hd hc hn b (FiniteIdeal.one_invertible R)
    (by rw [FiniteIdeal.support_one]; exact empty_subset _)
  rwa [one_mul] at p

end AdaptedMaximal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
