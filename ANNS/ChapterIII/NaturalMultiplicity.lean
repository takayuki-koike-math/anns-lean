module

public import ANNS.ChapterIII.NaturalMaximal

/-! # ANNS III.2.71–72. Multiplicity growing without bound rules out a natural-number tower -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

variable {c : ℂ} {ψ : ℂ → ℂ} {D : Set (surface φ).space} {b : S ⟶ surface φ}

variable {O : Opens ℂ} {j : ℕ} {w : ℂ} {r₀ : ℂ → ℂ}
variable {u : ∀ x, AnalyticAt ℂ φ x}

open LocalCoordinates

theorem Expansion.contact (l : Expansion u D O c (j+1) r₀)
    (e : c ≠ 0) (d : Thin (surface φ) D) :
    Contact D l.morphism (link O c j) (mark l.center j) := by
  let f := link O c j ≫ l.morphism
  let o := mark l.center j
  let a := globalGerm (surface φ) (f.val.base o) (Sheets.difference φ c)
  refine Contact.of_parameter (test_complex O c j) (test_reduced O c j)
    (dense_off l.center j) ?_ (scattered u d) a ?_ (l.link_image e)
  · rw [l.commutes]
    exact l.lower.avoids
  apply ((surface φ).germValue_eq_zero _ _).mp
  change atPoint (surface φ) (f.val.base o) (Sheets.difference φ c) = 0
  rw [difference_value,show f = l.lower.morphism from l.commutes,l.lower.position,
    parametrization,triple₀,show o = mark l.center j from rfl,mark_coords,pair₀,sub_self]

theorem Expansion.trial (l : Expansion u D O c j r₀) (e : c ≠ 0)
    (d : Thin (surface φ) D) (a : φ 0 ≠ 0) : Trial D j l.morphism := by
  induction j generalizing r₀ with
  | zero =>
    obtain ⟨B,C,v⟩ := l.two_branches a e
    exact .stop v
  | succ j ih =>
    refine .step (l.contact e d) ?_
    rw [l.commutes]
    exact ih l.lower

theorem unbounded (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0)
    (h : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j) : NaturalTower.Unbounded (surface φ) := by
  intro D d j
  obtain ⟨c,e,b⟩ := h j
  obtain ⟨O,r,l⟩ := b.expansion u d
  exact ⟨_,_,l.trial e d a⟩

theorem obstruction (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0)
    (h : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j)
    (π : T ⟶ surface φ) (g : IsComplexManifold T) :
    ¬ Nonempty (Tower π (singular (surface φ))) :=
  (unbounded u a h).no_tower (detects u) g

theorem no_input (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0)
    (h : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j) : ¬ DesingularizationInput :=
  (unbounded u a h).no_input (detects u) (surface_complex u) (surface_reduced u)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
