module

public import ANNS.ChapterIII.SamuelSheafRepresent

/-! # ANNS III.2.71–72. One finite family of functions generates all ambient jets nearby -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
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

def cutDecision (ι : Type) (k : ℕ) : DecidableEq (Cut ι k) := inferInstance

def Spans (s : Cut (Fin m) k → Sections (model Ω).space W) : Prop :=
  ∀ (q : Ω) (hq : q ∈ W),
    IsUnit (@Matrix.det _ (cutDecision (Fin m) k) _ _ _
      ((modelAxes q).table Subtype.val (fun j => germAt (model Ω) hq (s j))))

theorem Spans.cut {s : Cut (Fin m) k → Sections (model Ω).space W}
    (h : Spans (Ω := Ω) (W := W) s) {V : Opens Ω} (v : V ≤ W) :
    Spans (Ω := Ω) fun j => LocalEquation.cut v (s j) := by
  intro q hq
  rw [funext fun j => germAt_res (R := model Ω) v hq (s j)]
  exact h q (v hq)

theorem spans_near (p : Ω) (k : ℕ) :
    ∃ U : Opens Ω, p ∈ U ∧ ∃ s : Cut (Fin m) k → Sections (model Ω).space U, Spans (Ω := Ω) (W := U) s := by
  obtain ⟨a,r⟩ := (modelAxes p).full_table k
  obtain ⟨V,hv,s,e⟩ := common_functions (R := model Ω) (x := p) a
  obtain ⟨z,t⟩ := minor_section_any (Ω := Ω) (dec := cutDecision (Fin m) k) s Subtype.val
  have u : IsUnit (germAt (model Ω) hv z) := by
    rw [t,funext e]
    exact r
  have h : ∀ᶠ q in 𝓝 p, q ∈ V ∧ ∀ hq : q ∈ V, IsUnit (germAt (model Ω) hq z) :=
    (V.isOpen.eventually_mem hv).and (unit_near hv z u)
  obtain ⟨U,l,o,b⟩ := mem_nhds_iff.mp h
  let W : Opens Ω := ⟨U,o⟩
  have g : W ≤ V := fun q hq => (l hq).1
  refine ⟨W,b,fun j => LocalEquation.cut g (s j),?_⟩
  intro q hq
  have v := (l hq).2 (g hq)
  rw [t] at v
  rw [funext fun j => germAt_res (R := model Ω) g hq (s j)]
  exact v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
