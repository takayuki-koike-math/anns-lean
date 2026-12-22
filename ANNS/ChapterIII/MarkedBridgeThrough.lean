module

public import ANNS.ChapterIII.MarkedDescentCenter

/-! # ANNS III.2.71–72. Localizing two arrows through a common open chart. -/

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
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {Γ₀ : Comparisons S} {U₂ : Set L.space}
variable {j₀ j₃ j₄ : S ⟶ T} {l : L ⟶ R} {p₁ p₂ : L ⟶ S}
    {𝒱 : Set T.space} {Ω₁ : Set S.space} {ρ₁ ρ₂ : T ⟶ R}
variable {ℬ : Bridges R T} {ℭ : Bridges S L}
variable {O O₁ O₂ : LocRingSpC} {α : S ⟶ R} {β : L ⟶ T}
    {a₁ a₂ : O ⟶ S} {b₁ b₂ : O ⟶ L} {η : O ⟶ O₁} {γ : O₁ ⟶ R} {ξ : O₁ ⟶ T}

namespace Bridges

/-- A pair of arrows factoring through a common chart. -/
def Through (F : Bridges R T) (i : S ⟶ R) (j : S ⟶ T) : Prop :=
  ∃ (L : LocRingSpC) (a : L ⟶ R) (b : L ⟶ T) (q : S ⟶ L),
    F.part a b ∧ i = q ≫ a ∧ j = q ≫ b

theorem Through.comp (u : ℬ.Through i j₀) (q : L ⟶ S) :
    ℬ.Through (q ≫ i) (q ≫ j₀) := by
  obtain ⟨N,a,b,v,t,rfl,rfl⟩ := u
  exact ⟨_,_,_,q ≫ v,t,(Category.assoc _ _ _).symm,(Category.assoc _ _ _).symm⟩

theorem Through.localize {b₀ : O ⟶ T} (u : ℬ.Through (η ≫ γ) b₀)
    [LocallyRingedSpace.IsOpenImmersion γ.val] :
    ∃ (P : LocRingSpC) (d : P ⟶ O₁) (t : P ⟶ T) (p : O ⟶ P),
      LocallyRingedSpace.IsOpenImmersion d.val ∧ ℬ.part (d ≫ γ) t ∧
      η = p ≫ d ∧ b₀ = p ≫ t := by
  obtain ⟨N,a,b,q,r,e,l⟩ := u
  let _ := ℬ.first r
  obtain ⟨P,w,⟨s⟩⟩ := inverse_image a γ
  obtain ⟨p,hp,tp⟩ := factor_squares s e
  refine ⟨P,s.lift,w ≫ b,p,s.immersion,?_,hp.symm,?_⟩
  · rw [s.comm]
    exact ℬ.restrict r w (open_square_other s)
  rw [← Category.assoc,tp,l]

end Bridges

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
