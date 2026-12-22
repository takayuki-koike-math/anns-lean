module

public import ANNS.ChapterIII.MarkedMultiplicityNear

/-! # ANNS III.2.71–72. Normal crossings and support from a germwise relabelling. -/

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

/-- A closed relabelling which locally preserves all branches has the same
normal crossing charts after shrinking. -/
theorem boundary_of_match [Finite σ] (b : Boundary ℱ) (v : ∀ j, IsClosed (𝒟 j))
    (e : ∀ x, ∃ f : through 𝒟 x ≃ through ℱ x,
      ∀ i, ∀ᶠ y in 𝓝 x, y ∈ 𝒟 i.val ↔ y ∈ ℱ (f i).val) : Boundary 𝒟 := by
  apply of_axes b.manifold
  intro x
  obtain ⟨a⟩ := b.charts x
  obtain ⟨f,hf⟩ := e x
  have t : Tendsto a.map.val.base (𝓝 a.p) (𝓝 x) := by
    rw [show 𝓝 x = 𝓝 (a.map.val.base a.p) from congrArg nhds a.here.symm]
    exact a.map.val.base.hom.continuous.continuousAt
  apply axes_of_local v a.map a.p a.here (f.toEmbedding.trans a.slot)
  intro i
  filter_upwards [t.eventually (hf i)] with q hq
  exact hq.trans (a.on (f i).property q)

theorem selected_of_match [Fintype ι] [Fintype σ]
    (e : ∀ x, Nonempty (through 𝒟 x ≃ through ℱ x)) :
    selected 𝒟 Finset.univ = selected ℱ Finset.univ := by
  ext x
  obtain ⟨f⟩ := e x
  constructor
  · rintro ⟨i,_,hx⟩
    exact ⟨_,Finset.mem_univ _,(f ⟨i,hx⟩).property⟩
  rintro ⟨i,_,hx⟩
  exact ⟨_,Finset.mem_univ _,(f.symm ⟨i,hx⟩).property⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
