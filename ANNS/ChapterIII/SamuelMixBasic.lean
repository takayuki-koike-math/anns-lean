module

public import ANNS.ChapterIII.SamuelFiniteRanks

/-! # ANNS III.2.71–72. A single marked ideal for a finite system of positive marks -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 865000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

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

open ComplexTangent
variable {H₀ : ℕ → ℕ} {p : Ω}
variable {Γ : Comparisons R}

variable {V₀ : ι → FiniteIdeal R} {d₁ : ι → ℕ} {s₀ : Finset ι}

/-- Simultaneous control by one marked ideal, including the original
ideal with mark 1. Only the latter needs dense complement. -/
structure Mixture (Γ : Comparisons R) (A : FiniteIdeal R) (V₀ : ι → FiniteIdeal R)
    (d₁ : ι → ℕ) (s₀ : Finset ι) (M : FiniteIdeal R) (n : ℕ) : Prop where
  positive : 0 < n
  kept : Γ.Keeps M
  dense : Dense M.ideal.supportᶜ
  split : ∀ {T : LocRingSpC} {π : T ⟶ R} {k : ℕ} {r : Route π k} {N : FiniteIdeal T},
    r.Follow M n N → ∃ (D : FiniteIdeal T) (E : ι → FiniteIdeal T),
      r.Follow A 1 D ∧ (∀ i ∈ s₀, r.Follow (V₀ i) (d₁ i) (E i)) ∧
        ∀ y : T.space, y ∈ locus N.ideal n ↔ y ∈ locus D.ideal 1 ∧
          ∀ i ∈ s₀, y ∈ locus (E i).ideal (d₁ i)

namespace Mixture

theorem start (a : Γ.Keeps A) (b₀ : Dense A.ideal.supportᶜ) (V₀ : ι → FiniteIdeal R)
    (d₁ : ι → ℕ) : Mixture Γ A V₀ d₁ ∅ A 1 := by
  refine ⟨Nat.one_pos,a,b₀,?_⟩
  intro T π k r N e
  exact ⟨N,fun _ => N,e,by simp,by simp⟩

theorem dense_mix (h : IsComplexManifold R) (a : Dense M.ideal.supportᶜ)
    (p₀ : 0 < n) (p₁ : 0 < m) (B : FiniteIdeal R) :
    Dense (M.mix n B m).ideal.supportᶜ := by
  apply dense_support (n := n*m) h
  rw [FiniteIdeal.locus_mix h p₀ p₁]
  exact (dense_locus a p₀).mono (compl_subset_compl.mpr inter_subset_left)

end Mixture

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
