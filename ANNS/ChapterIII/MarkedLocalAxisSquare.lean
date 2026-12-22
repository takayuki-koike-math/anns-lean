module

public import ANNS.ChapterIII.MarkedLocalAxisDefs

/-! # ANNS III.2.71–72. Open base change for labelled strict transforms and local contact charts. -/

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
attribute [local instance] LocalAxis.immersion
variable {c : LocalAxis A n ℱ}

theorem inverse_square [LocallyRingedSpace.IsOpenImmersion i.val]
    (s : Square i q π) (ℱ : ι → Set R.space) :
    inverse s.lift (inverse π ℱ) = inverse q (inverse i ℱ) := by
  change inverse (s.lift ≫ π) ℱ = inverse (q ≫ i) ℱ
  rw [s.comm]

theorem AxesNear.restrict [Fintype ι] (w : AxesNear A n ℱ)
    (π : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion π.val] :
    AxesNear (A.pull π) n (inverse π ℱ) := by
  intro y hy
  rw [A.locus_pull] at hy
  obtain ⟨u,e⟩ := w _ hy
  obtain ⟨L,q,⟨s⟩⟩ := inverse_image u.incl π
  let _ := open_square_other s
  refine ⟨⟨L,s.lift,s.immersion,OpenRestriction.manifold q u.smooth,
    u.eqn.pull q,?_,?_⟩,s.above e⟩
  · rw [← FiniteIdeal.pull_comp,s.comm,FiniteIdeal.pull_comp]
    exact u.contact.restrict q
  rw [u.eqn.support_pull,inverse_square s,← inverse_augmented]
  exact u.snc.restrict q

theorem strict_square [LocallyRingedSpace.IsOpenImmersion i.val] (s : Square i q π)
    (Z K : Set R.space) :
    s.lift.val.base ⁻¹' strict π Z K = strict q (i.val.base ⁻¹' Z) (i.val.base ⁻¹' K) := by
  have h : IsOpenMap s.lift.val.base := s.immersion.base_open.isOpenMap
  rw [strict,strict,h.preimage_closure_eq_closure_preimage s.lift.val.base.hom.continuous]
  change closure ((s.lift ≫ π).val.base ⁻¹' (K \ Z)) = _
  rw [s.comm,← preimage_sdiff]
  rfl

theorem after_square [LocallyRingedSpace.IsOpenImmersion i.val] (s : Square i q π)
    (ℱ : ι → Set R.space) (Z : Set R.space) :
    inverse s.lift (after π ℱ Z) = after q (inverse i ℱ) (i.val.base ⁻¹' Z) := by
  funext j
  cases j with
  | none =>
    change (s.lift ≫ π).val.base ⁻¹' Z = (q ≫ i).val.base ⁻¹' Z
    rw [s.comm]
  | some j => exact strict_square s Z (ℱ j)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
