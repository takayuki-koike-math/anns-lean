module

public import ANNS.ChapterIII.MarkedFixedExtensionJoint

/-! # ANNS III.2.71–72. Induction on the additional labels under a stable marked condition. -/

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
variable {Y₀ : Set R.space}
variable {Φ : InvariantCondition}

theorem SolvesFixed.more (s : Stable Φ) (w : SolvesFixed Φ ↑(d+1) k)
    (u : EquivariantMaximal d) : SolvesFixed Φ ↑(d+1) (k+1) := by
  intro R Γ Y Z K A n v g a p hd hc hn
  obtain ⟨M,U,t,m,h,b,rfl⟩ := v.split
  exact w.joint_step s (h.joint t A u g a hd hc hn) t h b g a m p hd hc hn rfl rfl

theorem SolvesFixed.all (s : Stable Φ) (w : SolvesFixed Φ ↑(d+1) 0)
    (u : EquivariantMaximal d) (k : ℕ) : SolvesFixed Φ ↑(d+1) k := by
  induction k with
  | zero => exact w
  | succ k ih => exact ih.more s u

theorem SolvesFixed.boundary (s : Stable Φ) (w : SolvesFixed Φ ↑(d+1) 0)
    (u : EquivariantMaximal d) (z : FixedBoundary Γ Z) (g : Γ.Generated)
    (a : Γ.Keeps A) (p : Φ R Γ ∅ A n) (hd : ∀ x, localDim R x ≤ ↑(d+1))
    (hc : IsCompact K) (hn : 0 < n) : EquivariantResolution Γ Z A n K := by
  obtain ⟨k,v⟩ := FixedExtension.of_boundary z
  exact w.all s u k v g a p hd hc hn

theorem SolvesFixed.step (s : Stable Φ) (w : SolvesFixed Φ ↑(d+1) 0)
    (u : EquivariantMaximal d)
    (start : ∀ {R : LocRingSpC} {Γ : Comparisons R} {A : FiniteIdeal R} {n : ℕ},
      IsComplexManifold R → Γ.Generated → Γ.Keeps A → (∀ x, localDim R x ≤ ↑(d+1)) →
        0 < n → MaximalOrder A.ideal n → Φ R Γ ∅ A n) :
    EquivariantMaximal ↑(d+1) := by
  intro R Γ Z A n K g z a hd hc hn t
  exact w.boundary s u z g a (start z.labelled.simple.1.1.1 g a hd hn t) hd hc hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
