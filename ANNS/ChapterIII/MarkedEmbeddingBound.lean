module

public import ANNS.ChapterIII.MarkedTailResult
public import ANNS.ChapterIII.SmoothEquation

/-! # ANNS III.2.71–72. A local generator bound forces independent linear terms. -/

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

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

variable [IsLocalRing O] [IsNoetherianRing O]

theorem IndependentClasses.of_generators (t : Fin m → O)
    (u : P₀ ≤ Ideal.span (range t) ⊔ maximalIdeal O ^ 2)
    (e : maximalIdeal O = I₀ ⊔ (Ideal.span (range t) ⊔ maximalIdeal O ^ 2))
    (h : ↑(m+d) ≤ ringKrullDim O) : IndependentClasses I₀ P₀ d := by
  induction d generalizing m P₀ with
  | zero => trivial
  | succ d ih =>
    have v : ¬ I₀ ≤ P₀ := by
      intro w
      rw [sup_eq_right.mpr (w.trans u)] at e
      have a : (↑(m+(d+1)) : Dimension.Value) ≤ ↑m :=
        h.trans (Along.parameter_drop t e le_rfl)
      have : m+(d+1) ≤ m := by exact_mod_cast a
      omega
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp v
    let t' : Fin (m+1) → O := Fin.cons z t
    have f : range t' = insert z (range t) := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        cases i using Fin.cases with
        | zero => exact .inl rfl
        | succ i => exact .inr ⟨i,rfl⟩
      rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,rfl⟩
    have g : Ideal.span (range t') ⊔ maximalIdeal O ^ 2 =
        (Ideal.span (range t) ⊔ maximalIdeal O ^ 2) ⊔ Ideal.span {z} := by
      rw [f,Ideal.span_insert]
      ac_rfl
    refine ⟨z,hz,hz',ih t' ?_ ?_ ?_⟩
    · rw [g]
      exact sup_le_sup u le_rfl
    · rw [g,← sup_assoc,← e]
      symm
      apply sup_eq_left.mpr
      exact (Ideal.span_le.mpr (singleton_subset_iff.mpr hz)).trans (le_sup_left.trans_eq e.symm)
    rwa [show m+1+d = m+(d+1) by omega]

theorem LinearRankAtLeast.of_generators (t : Fin m → O)
    (e : maximalIdeal O = Ideal.span (range t) ⊔ I₀)
    (h : ↑(m+d) ≤ ringKrullDim O) : LinearRankAtLeast I₀ d := by
  apply IndependentClasses.of_generators t le_sup_right _ h
  rw [← sup_assoc,sup_comm I₀,← e,sup_eq_left.mpr (Ideal.pow_le_self (by decide))]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
