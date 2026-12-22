module

public import ANNS.ChapterIII.MarkedTaylorEquality
public import ANNS.ChapterIII.MarkedHomogeneousCompare

/-! # ANNS III.2.71–72. Homogenized ideals have identical images under infinitesimally close local isomorphisms. -/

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

theorem FiniteIdeal.homogenize_map {B : Type} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (A : FiniteIdeal R) (h : IsComplexManifold R) (n : ℕ)
    (x : R.space) (f g : LocalRing R x →+* B)
    (hf : Function.Surjective f) (hg : Function.Bijective g)
    (e : ∀ z, f (constants R x z) = g (constants R x z))
    (u : ∀ a, f a - g a ∈ Ideal.map g ((A.derived h n).atPoint x)) :
    Ideal.map f ((A.homogenize h n).atPoint x) =
      Ideal.map g ((A.homogenize h n).atPoint x) := by
  let _ := ((corollary_2_5 h).2 x).1
  obtain ⟨r,⟨w⟩⟩ := maximal_frame h x
  apply Taylor.map_eq f g w hf hg (complex_residue R x) e (fun i => u (w.coord i)) _ (n+1)
  · rw [← Ideal.map_pow,← FiniteIdeal.pow_at]
    exact Ideal.map_mono (A.last_power_le_homogenize h n x)
  · intro j hj
    rw [← FiniteIdeal.derived_at h,← Ideal.map_pow,← Ideal.map_mul,
      ← FiniteIdeal.pow_at,← FiniteIdeal.mul_at]
    exact Ideal.map_mono (A.homogenize_absorb h n j (Nat.le_of_lt_succ hj) x)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
