module

public import ANNS.ChapterIII.MarkedMultiplicityRelabel

/-! # ANNS III.2.71–72. The exponent graph identifies all branches after the canonical splitting. -/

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

/-- At each point, matching old labels with a possibly non-invariant
monomial display gives the graph of the exponent function on the layers. -/
theorem layers_graph [Fintype ι] [Fintype σ] (b : Boundary ℱ) (c : Boundary 𝒟)
    (e : selected ℱ Finset.univ = selected 𝒟 Finset.univ)
    (u : σ → ℕ) (h : ∀ j, u j ≤ d) (x : R.space) :
    ∃ (f : through ℱ x ≃ through 𝒟 x)
      (g : through ℱ x ≃ through (layers ℱ (Threshold.single c u) d) x),
      (∀ i, ∀ᶠ y in 𝓝 x, y ∈ ℱ i.val ↔ y ∈ 𝒟 (f i).val) ∧
      (∀ i, ∀ᶠ y in 𝓝 x, y ∈ ℱ i.val ↔ y ∈ layers ℱ (Threshold.single c u) d (g i).val) ∧
      (∀ i, (g i).val.2.val = u (f i).val) := by
  obtain ⟨f,a⟩ := branch_equiv b c e x
  let D := layers ℱ (Threshold.single c u) d
  have l (i : through ℱ x) (t : Fin (d+1)) :
      ∀ᶠ y in 𝓝 x, y ∈ D (i.val,t) ↔ y ∈ ℱ i.val ∧ t.val = u (f i).val :=
    layers_near b c e u ((a i).mono fun _ h => h.mp) t
  let p (i : through ℱ x) : Fin (d+1) := ⟨u (f i).val,Nat.lt_succ_of_le (h _)⟩
  let g : through ℱ x → through D x := fun i =>
    ⟨(i.val,p i),(l i (p i)).self_of_nhds.mpr ⟨i.property,rfl⟩⟩
  have v : Function.Injective g := by
    intro i j h
    exact Subtype.ext (congrArg (fun k : through D x => k.val.1) h)
  have w : Function.Surjective g := by
    rintro ⟨⟨i,t⟩,hi⟩
    let j : through ℱ x := ⟨i,stratumOrder.subset b i _ _ hi⟩
    refine ⟨j,Subtype.ext (Prod.ext rfl (Fin.ext ?_))⟩
    exact ((l j t).self_of_nhds.mp hi).2.symm
  refine ⟨f,Equiv.ofBijective g ⟨v,w⟩,a,?_,fun _ => rfl⟩
  intro i
  filter_upwards [l i (p i)] with y hy
  exact ⟨fun h => hy.mpr ⟨h,rfl⟩,fun h => (hy.mp h).1⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
