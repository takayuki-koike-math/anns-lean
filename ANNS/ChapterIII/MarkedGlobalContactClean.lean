module

public import ANNS.ChapterIII.MarkedGlobalContactBoundary

/-! # ANNS III.2.71–72. Realize the result over a neighborhood with an arbitrary initial simple divisor. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

theorem Contact.clean_boundary (c : Contact g A n M) (z : Simple R Z)
    (u : AdaptedMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    CleanNear g Z A (n+1) K := by
  obtain ⟨U,hU,b⟩ := Labelled.near z hc
  let i := inclusion R U
  have e : K ⊆ range i.val.base := by rw [OpenLift.incl_range]; exact hU
  apply CleanNear.descend i e
  apply b.realize
  apply (c.restrict i).adapted_boundary u b.simple _ (compact_preimage_open i e hc)
  intro y
  rw [← Dimension.open_eq i]
  exact hd _

theorem Contact.clean_three (c : Contact g A n M) (z : Simple R Z)
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    CleanNear g Z A (n+1) K := by
  apply c.clean_boundary (d := 2) z _ _ hc
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact adapted_two
  simpa using hd

theorem SimpleEquation.clean_subscheme (g : IsComplexManifold R) (w : SimpleEquation M)
    (e : M ≤ A) (z : Simple R Z) (hd : ∀ x, localDim R x ≤ 3)
    (hc : IsCompact K) : CleanNear g Z A 1 K :=
  (w.contact_of_power (n := 0) g (A := A) (by rwa [zero_add,pow_one])).clean_three z hd hc

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
