module

public import ANNS.ChapterIII.MarkedLinkInvariant

/-! # ANNS III.2.71–72. The invariant Cartier center of the components contained in the order locus. -/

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
variable {f₀ : M.ideal.object ⟶ S} {f₁ : N.ideal.object ⟶ L}
    {a : N.ideal.object ⟶ M.ideal.object}
    {l₁ l₂ : G.ideal.object ⟶ M.ideal.object} {Δ₀ : Comparisons L}
variable {W₁ W₂ : Set S.space}

/-- On a comparison-invariant union of components, choose the canonical
Cartier center and retain invariance in addition to the transformed support. -/
theorem SimpleEquation.remove_fixed (g : IsComplexManifold R) (w : SimpleEquation M)
    (v : AnalyticSubset R Z) (m : Γ.Fixed M.ideal.support) (s : Γ.Fixed Z) :
    ∃ (F : Set R.space) (b : Stage (𝟙 R) F) (a : AlongCenter M.ideal F 1),
      F ⊆ Z ∧ Γ.Fixed F ∧ SimpleEquation (M.up b a) ∧
      (M.up b a).ideal.support = closure (M.ideal.support \ Z) := by
  let H := interior (M.ideal.inclusionMap.val.base ⁻¹' Z)
  let F := M.ideal.inclusionMap.val.base '' H
  have c : IsClopen H := open_part (w.manifold g) (analytic_preimage v _)
  have e : F ⊆ Z := (image_mono interior_subset).trans (image_preimage_subset _ _)
  have p : M.ideal.support \ F = closure (M.ideal.support \ Z) :=
    (outside_open_part M Z).antisymm
      (closure_minimal (sdiff_subset_sdiff Subset.rfl e) (closed_remainder M c.isOpen))
  obtain ⟨b,a,t,f⟩ := w.clopen_stage g c
  refine ⟨F,b,a,e,?_,t,f.trans p⟩
  have r : F = M.ideal.support \ closure (M.ideal.support \ Z) := by
    rw [← p]
    refine Subset.antisymm (fun y hy => ⟨inside_ambient M H hy,fun t => t.2 hy⟩) ?_
    exact fun y hy => not_not.mp (fun n => hy.2 ⟨hy.1,n⟩)
  rw [r]
  intro L i j hi hj u
  have q : Γ.Fixed (M.ideal.support \ Z) := Comparisons.Fixed.diff m s
  rw [preimage_sdiff,preimage_sdiff,m u,Comparisons.Fixed.closure q u]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
