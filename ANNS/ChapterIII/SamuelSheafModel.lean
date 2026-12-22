module

public import ANNS.ChapterIII.SamuelSheafFrame

/-! # ANNS III.2.71–72. Presenting the filtered minor system by actual sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 625000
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
variable {W : Opens Ω}
attribute [local instance] modelRing

def minorSystem (h : IsComplexManifold R) (P : System R) (k n d : ℕ) : System R :=
  fun x => by
    let _ := ((corollary_2_5 h).2 x).1
    exact minorIdeal (constants R x) (P x) k n d

theorem minorSystem_at (h : IsComplexManifold R) (P : System R) (k n d : ℕ)
    (x : R.space) [IsNoetherianRing (LocalRing R x)] :
    minorSystem h P k n d x = minorIdeal (constants R x) (P x) k n d := rfl

variable {P₀ : System (model Ω)}

theorem model_description [Fintype σ] {z : σ → Sections (model Ω).space W}
    (hz : Described P₀ W z) {s : Cut (Fin m) k → Sections (model Ω).space W}
    (hs : Spans s) (n d : ℕ) :
    ∃ v : Picks (Fin m) k n d × (Fin n → σ × Cut (Fin m) k) → Sections (model Ω).space W,
      Described (minorSystem (example_2_3_domain Ω) P₀ k n d) W v := by
  let τ := Picks (Fin m) k n d × (Fin n → σ × Cut (Fin m) k)
  let y (q : τ) (j : Fin n) := s (q.2 j).2 * z (q.2 j).1
  choose v e using fun q : τ => minor_section_any (Ω := Ω) (y q) (indices q.1)
  refine ⟨v,?_⟩
  intro x hx
  rw [minorSystem_at,(modelAxes x).intrinsic,
    (modelAxes x).minors_span (hs x hx) (hz x hx)]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext q
  rw [e]
  simp [y,products,Function.comp_def]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
