module

public import ANNS.ChapterIII.MarkedNearbyPropagation

/-! # ANNS III.2.71–72. Pullbacks by congruent maps agree in the quotient by the specified ideal. -/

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

theorem CongruentAt.le_sup (e : CongruentAt φ ψ y Q) (A : FiniteIdeal R) :
    (A.pull φ).atPoint y ≤ Q ⊔ (A.pull ψ).atPoint y := by
  rw [← pointMap_ideal φ y e.point A,← pointMap_ideal ψ y rfl A,
    Ideal.map_le_iff_le_comap]
  intro z hz
  rw [Ideal.mem_comap]
  rw [← sub_add_cancel (pointMap φ y e.point z) (pointMap ψ y rfl z)]
  exact Ideal.add_mem _
    (Ideal.mem_sup_left (e.diff e.point rfl z))
    (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hz))

namespace AgreeOn

theorem symm (e : AgreeOn φ ψ D) : AgreeOn ψ φ D :=
  fun _ u => (e _ u).symm

theorem trans (e : AgreeOn φ ψ D) (a : AgreeOn ψ χ D) : AgreeOn φ χ D :=
  fun _ u => (e _ u).trans (a _ u)

theorem mono (e : AgreeOn φ ψ D) (v : D ≤ E) : AgreeOn φ ψ E := by
  have h := FiniteIdeal.loci v 1
  rw [locus_one,locus_one] at h
  exact fun y u => (e y (h u)).mono (v y)

theorem postcomp (e : AgreeOn φ ψ D) (f : R ⟶ S) : AgreeOn (φ ≫ f) (ψ ≫ f) D :=
  fun _ u => (e _ u).postcomp f

theorem pull_le (e : AgreeOn φ ψ D) (A : FiniteIdeal R) :
    A.pull φ ≤ D ⊔ A.pull ψ := by
  intro y
  rw [FiniteIdeal.sup_at]
  by_cases v : y ∈ D.ideal.support
  · exact (e y v).le_sup A
  rw [show D.atPoint y = ⊤ from D.ideal.off_support v,top_sup_eq]
  exact le_top

theorem pull_sup (e : AgreeOn φ ψ D) (A : FiniteIdeal R) :
    D ⊔ A.pull φ = D ⊔ A.pull ψ :=
  le_antisymm (sup_le le_sup_left (e.pull_le A)) (sup_le le_sup_left (e.symm.pull_le A))

theorem pull_eq (e : AgreeOn φ ψ D) (a : D ≤ A.pull φ) (b : D ≤ A.pull ψ) :
    A.pull φ = A.pull ψ := by
  simpa only [sup_eq_right.mpr a,sup_eq_right.mpr b] using e.pull_sup A

end AgreeOn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
