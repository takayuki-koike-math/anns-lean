module

public import ANNS.ChapterIII.MarkedInvariantMarkSupported

/-! # ANNS III.2.71–72. Reducing arbitrary bounded order to equivariant resolution at maximal order. -/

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

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {Γ₀ : Comparisons S}
variable {𝒟 : σ → Set R.space} {α : Type} {𝒜 : α → Set R.space}
attribute [local instance] Axes.immersion
open Threshold
variable {u : ι → ℕ} {E₀ : Faces ι}

def EquivariantMaximal (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} {Γ : Comparisons R} {Z : Set R.space} {A : FiniteIdeal R}
    {n : ℕ} {K : Set R.space}, Γ.Generated → FixedBoundary Γ Z → Γ.Keeps A →
    (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
      MaximalOrder A.ideal n → EquivariantResolution Γ Z A n K

namespace EquivariantMaximal

theorem residual (w : EquivariantMaximal δ) (l : Γ.Generated) (z : FixedBoundary Γ Z)
    (v₀ : Γ.Keeps M) (v₁ : Γ.Keeps B) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : ResidualBound (M*B) n B d)
    (p : Modules.Invertible M.ideal.asModule) (s : M.ideal.support ⊆ Z) :
    EquivariantResolution Γ Z (M*B) n K := by
  induction d generalizing R with
  | zero => exact a.invariant_zero z l p s v₀ hc hn
  | succ d ih =>
    have g := z.labelled.simple.1.1.1
    have hm := Nat.succ_pos d
    have t := w l z (Comparisons.Keeps.mix (v₀.mul v₁) v₁ n (d+1)) hd hc
      (Nat.mul_pos hn hm) (a.maximal g hn hm)
    apply t.bind g l z hc (Dominates.mix_left g hn hm)
    intro T π k r D q f u y c
    obtain ⟨D',E,b,v,h⟩ := f.residual g hn
    obtain rfl := u.unique b
    obtain ⟨N,t,e,r₀,rfl⟩ := a.invariant_factor g p s l v₀ q u v
    apply ih (q.generated l g) y r₀ (q.keeps l g v₁ v) _ c h t e
    intro x
    rw [r.localDim g x]
    exact hd _

theorem bounded (w : EquivariantMaximal δ) (l : Γ.Generated)
    (z : FixedBoundary Γ Z) (v : Γ.Keeps A) (hd : ∀ x, localDim R x ≤ δ)
    (hc : IsCompact K) (hn : 0 < n) (a : MaximalOrder A.ideal d) :
    EquivariantResolution Γ Z A n K := by
  have b : ResidualBound (1*A) n A d := ResidualBound.start a _ _
  have p := residual w l z (Comparisons.Keeps.one Γ) v hd hc hn b (FiniteIdeal.one_invertible R)
    (by rw [FiniteIdeal.support_one]; exact empty_subset _)
  rwa [one_mul] at p

end EquivariantMaximal

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
