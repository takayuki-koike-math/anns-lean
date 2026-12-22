module

public import ANNS.ChapterIII.MarkedDerivative

/-! # ANNS III.2.71–72. Local finite generation of all differential ideals in a model domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {p : Ω}

open Oka.AnalyticSheaf
open scoped HolStalk
variable {W : Opens Ω}

def first (P : System R) : System R := fun x => diff (constants R x) (P x)

def derivatives (s : ι → Sections (model Ω).space W) :
    Fin m × ι → Sections (model Ω).space W :=
  fun p => differentiate (s p.2) (Pi.single p.1 1)

theorem Described.derivatives {P : System (model Ω)} {s : ι → Sections (model Ω).space W}
    (a : Described P W s) :
    Described (first P) W (Sum.elim s (Marked.derivatives s)) := by
  let Q : System (model Ω) := fun z => Ideal.span (Set.range fun j : Fin m × ι =>
    if hz : z ∈ W then (modelFrame (Ω := Ω) z).dir j.1 (germAt (model Ω) hz (s j.2))
    else 0)
  have b : Described Q W (Marked.derivatives s) := by
    intro z hz
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext j
    dsimp only [modelFrame,Marked.derivatives]
    rw [dite_eq_left hz]
    exact partial_germ _ _ _
  intro z hz
  let _ := ((corollary_2_5 (example_2_3_domain Ω)).2 z).1
  have e := (modelFrame (Ω := Ω) z).diff_generators (complex_residue _ _) (a z hz)
  have he : first P z = P z ⊔ Q z := by
    unfold first
    rw [e]
    unfold Q
    simp only [dite_eq_left hz]
  exact he.trans (a.sum b z hz)

theorem Local.model_first {P : System (model Ω)} (h : Local P) : Local (first P) := by
  intro z
  obtain ⟨U,hz,n,s,e⟩ := h z
  exact e.derivatives.finite hz

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
