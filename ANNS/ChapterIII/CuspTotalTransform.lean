module

public import ANNS.ChapterIII.CuspPrimeTransforms

/-! # ANNS III.2.73. Formula (169) for the actual composite morphism, and identification of the strict cusp. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

namespace Cusp

open PlaneCusp Panel Principal Cartier Cartier.Pullback LocalEquation Fractions Twist
open ANNS.ChapterIII.VanishingOrder
open scoped ENat

attribute [local instance] Center.separated Center.countable

theorem mod₂ : Over π₂ {PlaneCusp.origin} :=
  A₁.modification.comp A₀.modification A₀.modification.analytic
    A₀.modification.downstairs subset_rfl (singleton_subset_iff.mpr center₂)

abbrev pull₃ := transform Node.A.manifold A₂.smooth (modification.full A₂.smooth)

theorem total_eq : pull₃ D₀ = D₃ := by
  have u := A₀.modification.full A₀.smooth
  have v := A₁.modification.full A₁.smooth
  have w := A₂.modification.full A₂.smooth
  unfold pull₃
  rw [transform_comp Node.A.manifold A₁.smooth A₂.smooth (v.comp u) w,
    transform_comp Node.A.manifold A₀.smooth A₁.smooth u v,first_total,second_total,third_total]

theorem formula_169 :
    pull₃ D₀ = single C₃ + (2 : ℤ) • single E₁ + (3 : ℤ) • single E₂ + (6 : ℤ) • single E₃ :=
  total_eq.trans third_divisor

theorem strict_cusp :
    liftPrime Node.A.manifold A₂.smooth modification A₀.small divisorC = C₃ := by
  have e : liftPrime Node.A.manifold A₁.smooth mod₂ A₀.small divisorC = C₂ :=
    lift_comp Node.A.manifold A₀.smooth A₀.modification A₀.small
      A₁.smooth A₁.modification A₁.small mod₂ A₀.small subset_rfl
      (singleton_subset_iff.mpr center₂) divisorC
  rw [lift_comp Node.A.manifold A₁.smooth mod₂ A₀.small
    A₂.smooth A₂.modification A₂.small modification A₀.small subset_rfl
    (singleton_subset_iff.mpr origin₃),e]

theorem lift_mem (a : Panel M) [T2Space X] [SecondCountableTopology X]
    (P : Weil.Component M.object) {q : a.center.space} (hq : q ∈ (a.lift P).val) :
    a.center.proj q ∈ P.val :=
  strict_subset a.down _ (analytic_closed P.property.1) hq

theorem contracted₁ : Exceptional π₃ {PlaneCusp.origin} E₁ := by
  intro z hz
  exact lift_mem A₁ A₀.exc (lift_mem A₂ (A₁.lift A₀.exc) hz)

theorem contracted₂ : Exceptional π₃ {PlaneCusp.origin} E₂ := by
  intro z hz
  have h : σ₂.val.base (σ₃.val.base z) = A₁.origin := lift_mem A₂ A₁.exc hz
  exact (congrArg σ₁.val.base h).trans center₂

theorem contracted₃ : Exceptional π₃ {PlaneCusp.origin} E₃ :=
  fun _ hz ↦ (congrArg π₂.val.base (show σ₃.val.base _ = A₂.origin from hz)).trans origin₃

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
