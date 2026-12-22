module

public import ANNS.ChapterIII.MarkedSymmetryTransform

/-! # ANNS III.2.71–72. All finite routes with invariant centers preserve every tracked label and control. -/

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

namespace Route

def Invariant : {R T : LocRingSpC} → {π : T ⟶ R} → {k : ℕ} →
    Route π k → Comparisons R → Prop
  | _,_,_,_,@Route.chart _ _ _ _,_ => True
  | _,_,_,_,@Route.blow _ _ _ Z _,Γ => Γ.Fixed Z
  | _,_,_,_,@Route.comp _ _ _ π _ _ _ r s,Γ =>
    r.Invariant Γ ∧ s.Invariant (Γ.carry π)

theorem Invariant.comp (v : r.Invariant Γ) (w : s.Invariant (Γ.carry π)) :
    (r.comp s).Invariant Γ := ⟨v,w⟩

theorem Invariant.generated (v : r.Invariant Γ) (e : Γ.Generated) (h : IsComplexManifold R) :
    (Γ.carry π).Generated := by
  induction r with
  | chart i => exact e.chart i
  | blow b => exact e.blow h b v
  | comp r s ih il =>
    rw [← Comparisons.carry_comp]
    exact il v.2 (ih v.1 e h) (r.manifold h)

theorem Invariant.labels (v : r.Invariant Γ) (e : Γ.Generated) (h : IsComplexManifold R)
    (p : Γ.Labels ℱ) : (Γ.carry π).Labels (r.family ℱ) := by
  induction r generalizing ι with
  | chart i => exact p.pull e (.chart i)
  | blow b => exact p.after_blow e b v
  | comp r s ih il =>
    rw [← Comparisons.carry_comp,family_comp]
    exact il v.2 (Invariant.generated v.1 e h) (r.manifold h) (ih v.1 e h p)

theorem Invariant.keeps (v : r.Invariant Γ) (e : Γ.Generated) (h : IsComplexManifold R)
    (p : Γ.Keeps A) (w : r.Follow A n D) : (Γ.carry π).Keeps D := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from w]
    exact p.pull e (.chart i)
  | blow b =>
    obtain ⟨a,rfl⟩ := w
    exact p.up e h b v a
  | comp r s ih il =>
    obtain ⟨B,b,d⟩ := w
    rw [← Comparisons.carry_comp]
    exact il v.2 (Invariant.generated v.1 e h) (r.manifold h) (ih v.1 e h p b) d

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
