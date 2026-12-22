module

public import ANNS.ChapterIII.NaturalFaces

/-! # ANNS III.2.71–72. The two parametrized germs separate off their common point -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 960000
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

theorem separate (u : ∀ x, AnalyticAt ℂ φ x) (a : φ 0 ≠ 0) (e : c ≠ 0) :
    ¬ ∀ᶠ w in 𝓝 c, ν u w = ν u (-w) := by
  intro j
  have z : (fun w : ℂ => φ (w^2)) =ᶠ[𝓝 c] (fun _ => 0) := by
    filter_upwards [j,eventually_ne_nhds e] with w hw hn
    have k := congrArg (fun p => point p 1) hw
    simp only [value,curve,triple₁,neg_sq,neg_mul] at k
    have t : w * φ (w^2) = 0 := by linear_combination (1/2 : ℂ) * k
    exact (mul_eq_zero.mp t).resolve_left hn
  have b : AnalyticOnNhd ℂ (fun w : ℂ => φ (w^2)) univ :=
    fun w _ => (u _).comp (Ramification.Square.analytic w)
  have p := b.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_univ (mem_univ c) z (mem_univ 0)
  exact a (by simpa using p)

theorem Root.opposite {u : ∀ x, AnalyticAt ℂ φ x} (r : Root c ψ) :
    ∀ᶠ w in 𝓝 c, (ν u (-w) ∈ face φ ψ → ν u w = ν u (-w)) ∧
      (ν u w ∈ face φ (-ψ) → ν u w = ν u (-w)) := by
  filter_upwards [r.left] with w hw
  constructor
  · intro h
    apply point_inj
    change point (ν u (-w)) 1 = ψ (point (ν u (-w)) 0) * φ (point (ν u (-w)) 0) at h
    simp only [value,curve,triple₀,triple₁,neg_sq,hw] at h
    rw [value,value,curve,curve,neg_sq,h]
  intro h
  apply point_inj
  change point (ν u w) 1 = -ψ (point (ν u w) 0) * φ (point (ν u w) 0) at h
  simp only [value,curve,triple₀,triple₁,hw] at h
  rw [value,value,curve,curve,neg_sq,h]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
