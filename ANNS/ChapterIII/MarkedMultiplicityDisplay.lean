module

public import ANNS.ChapterIII.MarkedMultiplicityGraph

/-! # ANNS III.2.71–72. Replacing any display by an intrinsic splitting of the given labels. -/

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

/-- Starting with any monomial presentation on the same support, replace
its labels by an invariant splitting of the prescribed original labels.
The new exponent of each label is its second index. -/
theorem layers_display [Fintype ι] [Fintype σ] (b : Boundary ℱ) (c : Boundary 𝒟)
    (e : selected ℱ Finset.univ = selected 𝒟 Finset.univ)
    (u : σ → ℕ) (h : ∀ j, u j ≤ d) (a : A = Threshold.single c u) :
    ∃ t : Boundary (layers ℱ A d),
      selected (layers ℱ A d) Finset.univ = selected ℱ Finset.univ ∧
      A = Threshold.single t (fun j => j.2.val) := by
  subst A
  let D := layers ℱ (Threshold.single c u) d
  have t : Boundary D := by
    apply boundary_of_match b (fun _ => isClosed_closure)
    intro x
    obtain ⟨f,g,_,w,_⟩ := layers_graph b c e u h x
    refine ⟨g.symm,fun i => ?_⟩
    have z := w (g.symm i)
    rw [g.apply_symm_apply] at z
    exact z.mono fun _ a => a.symm
  refine ⟨t,selected_of_match (fun x => ?_),?_⟩
  · obtain ⟨_,g,_⟩ := layers_graph b c e u h x
    exact ⟨g.symm⟩
  apply FiniteIdeal.ext
  intro x
  obtain ⟨f,g,v,w,l⟩ := layers_graph b c e u h x
  apply match_stalk c t _ _ (f.symm.trans g)
  · intro i
    have z := v (f.symm i)
    rw [f.apply_symm_apply] at z
    filter_upwards [z,w (f.symm i)] with y a r
    exact a.symm.trans r
  intro i
  have z := l (f.symm i)
  rw [f.apply_symm_apply] at z
  exact z.symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
