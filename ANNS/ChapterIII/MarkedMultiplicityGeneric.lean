module

public import ANNS.ChapterIII.MarkedMultiplicityLayers

/-! # ANNS III.2.71–72. Density of the single-branch stratum in every component and change of labels. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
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

theorem single_branch_transfer [Fintype ι] [Fintype σ] (b : Boundary ℱ) (d : Boundary 𝒟)
    (e : selected ℱ Finset.univ = selected 𝒟 Finset.univ)
    {i : ι} {j : σ} (u : through ℱ x = {i}) (v : x ∈ 𝒟 j) : through 𝒟 x = {j} := by
  obtain ⟨f,_⟩ := branch_equiv b d e x
  have w (z : through ℱ x) : z.val = i :=
    mem_singleton_iff.mp (u.le z.property)
  ext j'
  constructor
  · intro h
    have t : f.symm ⟨j',h⟩ = f.symm ⟨j,v⟩ :=
      Subtype.ext ((w _).trans (w _).symm)
    exact mem_singleton_iff.mpr (congrArg Subtype.val (f.symm.injective t))
  rintro (rfl : j' = j)
  exact v

theorem branch_dense [Fintype ι] (b : Boundary ℱ) (i : ι) :
    ℱ i ⊆ closure {x | through ℱ x = {i}} := by
  intro x hx
  apply mem_closure_iff.mpr
  intro U hu h
  let V : Opens R.space := ⟨U,hu⟩
  let j := inclusion R V
  obtain ⟨y,t⟩ := Threshold.isolated (b.restrict j) (i := i) ⟨⟨x,h⟩,hx⟩
  refine ⟨j.val.base y,y.property,?_⟩
  change through (inverse j ℱ) y = {i}
  rw [← active_eq,t,Finset.coe_singleton]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
