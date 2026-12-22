module

public import ANNS.ChapterIII.MarkedNearbyIdeals

/-! # ANNS III.2.71–72. A common neighborhood of agreement and its effect on cosupports. -/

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

theorem AgreeOn.of_image (ρ : S ⟶ T)
    (v : ∀ y ∈ range ρ.val.base, y ∈ D.ideal.support → CongruentAt φ ψ y (D.atPoint y)) :
    AgreeOn (ρ ≫ φ) (ρ ≫ ψ) (D.pull ρ) := by
  intro z hz
  rw [FiniteIdeal.support_pull] at hz
  exact (v _ ⟨z,rfl⟩ hz).restrict ρ

theorem CongruentAt.around (h : IsComplexManifold R) (g : IsComplexManifold T)
    (e : CongruentAt φ ψ y (D.atPoint y)) :
    ∃ U : Opens T.space, y ∈ U ∧
      AgreeOn (inclusion T U ≫ φ) (inclusion T U ≫ ψ) (D.pull (inclusion T U)) := by
  obtain ⟨U,u,v,w⟩ := mem_nhds_iff.mp (e.propagate h g)
  refine ⟨⟨U,v⟩,w,AgreeOn.of_image _ ?_⟩
  rintro _ ⟨z,rfl⟩
  exact u z.property

theorem AgreeOn.same_inverse (e : AgreeOn φ ψ D)
    (v : φ.val.base ⁻¹' Z ⊆ D.ideal.support) (w : ψ.val.base ⁻¹' Z ⊆ D.ideal.support) :
    φ.val.base ⁻¹' Z = ψ.val.base ⁻¹' Z := by
  apply le_antisymm
  · exact fun y hy => show ψ.val.base y ∈ Z from (e y (v hy)).point ▸ (show φ.val.base y ∈ Z from hy)
  · exact fun y hy => show φ.val.base y ∈ Z from (e y (w hy)).point.symm ▸ (show ψ.val.base y ∈ Z from hy)

theorem AgreeOn.homogenize (A : FiniteIdeal R) (h : IsComplexManifold R) (n : ℕ)
    [LocallyRingedSpace.IsOpenImmersion φ.val]
    [LocallyRingedSpace.IsOpenImmersion ψ.val]
    (e : AgreeOn φ ψ ((A.derived h n).pull ψ))
    (v : (A.derived h n).pull φ = (A.derived h n).pull ψ) :
    (A.homogenize h n).pull φ = (A.homogenize h n).pull ψ := by
  have t := congrArg (fun B : FiniteIdeal T => B.ideal.support) v
  rw [FiniteIdeal.support_pull,FiniteIdeal.support_pull,FiniteIdeal.derived_support] at t
  apply A.homogenize_pull h n t
  intro y hy
  exact e y (by rw [FiniteIdeal.support_pull,FiniteIdeal.derived_support]; exact hy)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
