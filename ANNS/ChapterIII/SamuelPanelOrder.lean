module

public import ANNS.ChapterIII.SamuelMixMarker

/-! # ANNS III.2.71–72. Reading a controlled order directly from the total transform -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1230000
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

variable {c₀ k₀ : ℕ} {ε : LocalRing T y}

theorem clear_iff {O : Type} [CommRing O] {a : O} {D P : Ideal O}
    (h : a ∈ O⁰) (n : ℕ) :
    Ideal.span {a^n} * D ≤ (Ideal.span {a} * P)^n ↔ D ≤ P^n := by
  rw [mul_pow,Ideal.span_singleton_pow]
  refine ⟨?_,fun l => Ideal.mul_mono_right l⟩
  intro e x hx
  obtain ⟨b,hb,g⟩ := Ideal.mem_span_singleton_mul.mp
    (e (Ideal.mem_span_singleton_mul.mpr ⟨x,hx,rfl⟩))
  rwa [← (mul_cancel_left_mem_nonZeroDivisors (pow_mem h n)).mp g]

theorem controlled_iff (h : IsComplexManifold R) (v : r.Follow A n D)
    (g : (r.exceptionalProduct h).atPoint y = Ideal.span {ε})
    (P₀ : Ideal (LocalRing T y)) :
    Ideal.map (Pullback.sharp π y) (A.atPoint (π.val.base y)) ≤ (Ideal.span {ε} * P₀)^n ↔
      D.atPoint y ≤ P₀^n := by
  rw [controlled_at h v y g]
  exact clear_iff (generator_regular (r.exceptional_line h) g) n

theorem controlled_locus (h : IsComplexManifold R) (v : r.Follow A n D)
    (g : (r.exceptionalProduct h).atPoint y = Ideal.span {ε}) :
    y ∈ locus D.ideal n ↔
      Ideal.map (Pullback.sharp π y) (A.atPoint (π.val.base y)) ≤
        (Ideal.span {ε} * maximalIdeal (LocalRing T y))^n :=
  (controlled_iff h v g _).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
