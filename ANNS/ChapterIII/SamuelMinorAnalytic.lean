module

public import ANNS.ChapterIII.SamuelMinorSections

/-! # ANNS III.2.71–72. Simultaneous derivatives and determinant sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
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

open Oka.AnalyticSheaf
open scoped HolStalk
variable {W : Opens Ω} [Fintype σ]

local instance modelRing (p : Ω) : IsNoetherianRing (LocalRing (model Ω) p) :=
  ((corollary_2_5 (example_2_3_domain Ω)).2 p).1

theorem differentiate_section (s : Sections (model Ω).space W) (t : Multiset (Fin m)) :
    ∃ z : Sections (model Ω).space W, ∀ (q : Ω) (hq : q ∈ W),
      germAt (model Ω) hq z = (modelAxes q).op t (germAt (model Ω) hq s) := by
  induction t using Multiset.induction_on with
  | empty => exact ⟨s,fun _ _ => rfl⟩
  | cons i t ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨differentiate z (Pi.single i 1),fun q hq => ?_⟩
    rw [Axes.step,← h q hq]
    exact (partial_germ z i hq).symm

theorem minor_section (z : σ → Sections (model Ω).space W) (t : σ → Multiset (Fin m)) :
    ∃ v : Sections (model Ω).space W, ∀ (q : Ω) (hq : q ∈ W),
      germAt (model Ω) hq v =
        ((modelAxes q).table t (fun j => germAt (model Ω) hq (z j))).det := by
  choose b e using fun i j => differentiate_section (z j) (t i)
  refine ⟨(Matrix.of b).det,fun q hq => ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => e i j q hq)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
