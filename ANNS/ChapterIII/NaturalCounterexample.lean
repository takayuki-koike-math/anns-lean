module

public import ANNS.ChapterIII.NaturalMultiplicity
public import Oka.GlobalZerosEntire

/-! # ANNS III.2.71–72. A counterexample to the globally natural-number-indexed input -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1010000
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

/-- Prescribe the Taylor orders 0,1,2,... at 0,1,2,... in the complex line. -/
theorem entire_exists :
    ∃ φ : ℂ → ℂ, (∀ x, AnalyticAt ℂ φ x) ∧ φ 0 ≠ 0 ∧
      ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j := by
  obtain ⟨φ,u,d⟩ := Oka.Grauert.GlobalZeros.taylor_orders id
  refine ⟨φ,u,?_,?_⟩
  · obtain ⟨g,_,h,e⟩ := d 0
    have t := e.self_of_nhds
    simp only [id_eq,Nat.cast_zero,pow_zero,one_mul] at t h
    exact (t.trans h) ▸ one_ne_zero
  intro j
  obtain ⟨c,h⟩ := Ramification.Square.onto ((j+1 : ℕ) : ℂ)
  change c^2 = ((j+1 : ℕ) : ℂ) at h
  have e : c ≠ 0 := by
    intro hc
    have := (Nat.cast_ne_zero (R := ℂ)).mpr (Nat.succ_ne_zero j)
    exact this (h.symm.trans (by rw [hc]; norm_num))
  obtain ⟨g,v,_,b⟩ := d (j+1)
  refine ⟨c,e,g,?_,?_⟩
  · rwa [h]
  rw [h]
  exact b

theorem counterexample :
    ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
      ∀ (T : LocRingSpC) (π : T ⟶ R), IsComplexManifold T →
        ¬ Nonempty (Tower π (singular R)) := by
  obtain ⟨φ,u,a,h⟩ := entire_exists
  exact ⟨surface φ,surface_complex u,surface_reduced u,fun _ π => obstruction u a h π⟩

/-- This concerns the global natural-number order required of ANNS Towers. -/
theorem not_desingularizationInput : ¬ DesingularizationInput := by
  obtain ⟨φ,u,a,h⟩ := entire_exists
  exact no_input u a h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
