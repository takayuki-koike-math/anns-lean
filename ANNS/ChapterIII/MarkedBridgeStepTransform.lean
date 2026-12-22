module

public import ANNS.ChapterIII.MarkedBridgeStepSquare

/-! # ANNS III.2.71–72. Restriction of controlled transforms to a common blow-up chart. -/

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
variable {κ : O₂ ⟶ O₁} {u₁ : O ⟶ O₂} {Z₃ : Set O₁.space} {G₂ : FiniteIdeal L}

/-- Project a blow-up written in other local coordinates to a permissible route. -/
theorem stage_project [LocallyRingedSpace.IsOpenImmersion γ.val]
    [LocallyRingedSpace.IsOpenImmersion a₁.val] (b : Stage α Z)
    (a : AlongCenter A.ideal Z n) (e : a₁ ≫ α = η ≫ γ) :
    ∃ r : Route η 1, r.Follow (A.pull γ) n ((A.up b a).pull a₁) := by
  obtain ⟨N,p,⟨c⟩⟩ := inverse_image γ α
  obtain ⟨u,hu,t,l⟩ := factor_open c e
  subst a₁ η
  have v := stage_follows b a (stage_pull c b) rfl c
  rw [FiniteIdeal.pull_comp]
  exact ⟨_,v.comp (Route.chart_follow _ _ u)⟩

theorem stage_equiv [LocallyRingedSpace.IsOpenImmersion γ.val]
    [LocallyRingedSpace.IsOpenImmersion ξ.val]
    [LocallyRingedSpace.IsOpenImmersion a₁.val]
    [LocallyRingedSpace.IsOpenImmersion b₁.val]
    (ht : IsComplexManifold T) (b : Stage α Z) (t : Stage β Y)
    (a : AlongCenter A.ideal Z n) (d : AlongCenter D.ideal Y n)
    (e : a₁ ≫ α = η ≫ γ) (l : b₁ ≫ β = η ≫ ξ)
    (m : γ.val.base ⁻¹' Z = ξ.val.base ⁻¹' Y)
    (v : Equivalent (A.pull γ) n (D.pull ξ) n) :
    Equivalent ((A.up b a).pull a₁) n ((D.up t d).pull b₁) n := by
  obtain ⟨N,p,⟨c⟩⟩ := inverse_image γ α
  have s := stage_pull c b
  obtain ⟨c'⟩ := stage_other t s m
  obtain ⟨u,hu,h₁,h₂⟩ := factor_open c e
  have h₃ : u ≫ c'.lift = b₁ := by
    apply Route.cancel_stage ht t (Route.chart b₁)
    rw [Category.assoc,c'.comm,← Category.assoc,h₂,l]
  have r : Equivalent ((A.up b a).pull c.lift) n ((D.up t d).pull c'.lift) n :=
    v.tail (stage_follows b a s rfl c) (stage_follows t d s m c')
  rw [← h₁,← h₃,FiniteIdeal.pull_comp,FiniteIdeal.pull_comp]
  intro P q l s K
  exact r.tail (Route.chart_follow _ _ u) (Route.chart_follow _ _ u) s K

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
