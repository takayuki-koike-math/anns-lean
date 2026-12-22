module

public import ANNS.ChapterIII.MarkedMultiplicityDisplay

/-! # ANNS III.2.71–72. Invariant monomial presentation of an arbitrary supported invertible ideal over a compact set. -/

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

/-- Simultaneous monomial presentation of an invariant invertible ideal
on a compact neighborhood, with every label individually invariant. -/
theorem FixedBoundary.display (z : FixedBoundary Γ Z) (a : Γ.Generated)
    (p : Modules.Invertible M.ideal.asModule) (v : M.ideal.support ⊆ Z)
    (g : Γ.Keeps M) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (ι : Type) (_ : Fintype ι) (D : ι → Set (R.restrict U).space)
      (b : Boundary D) (u : ι → ℕ), K ⊆ U ∧
      (Γ.carry (inclusion R U)).Labels D ∧
      selected D Finset.univ = (inclusion R U).val.base ⁻¹' Z ∧
      M.pull (inclusion R U) = Threshold.single b u := by
  obtain ⟨U,σ,hσ,E,c,hU,w,t⟩ := Divisorial.simultaneous z.labelled.simple hc
  obtain ⟨u,f⟩ := t M p v
  let i := inclusion R U
  obtain ⟨ι,hι,D,b,l,e⟩ := z.pull a i
  let d := ∑ j, u j
  have h (j : σ) : u j ≤ d := Finset.single_le_sum (f := u)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨s,b₁,f₁⟩ := layers_display b c (e.trans w.symm) u h f
  exact ⟨U,ι × Fin (d+1),inferInstance,_,s,_,hU,
    Comparisons.Labels.layers l (g.pull a (.chart i)) d,b₁.trans e,f₁⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
