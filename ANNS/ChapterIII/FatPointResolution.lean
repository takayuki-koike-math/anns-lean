module

public import ANNS.ChapterIII.FatPointDivisor

/-! # ANNS III.2.74. Two blow-ups resolve the ideal. The first alone resolves its radical and fails for the given ideal. -/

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

namespace FatPoint

open PlaneCusp Panel PlanePair Principal Cartier Cartier.Pullback LocalEquation Fractions Twist Crossings
open ANNS.ChapterIII.VanishingOrder
open scoped ENat nonZeroDivisors

attribute [local instance] Center.separated Center.countable

theorem initial_not_principal : ¬ (I.atPoint PlaneCusp.origin).IsPrincipal := by
  intro h
  exact not_principal (principal_extended P.down Q.origin (by rw [first_center]; exact h))

theorem reduced_not_principal : ¬ (J.atPoint PlaneCusp.origin).IsPrincipal := by
  rw [J,pair_stalk]
  have := ((corollary_2_5 Node.A.manifold).2 PlaneCusp.origin).2.1
  simpa only [mul_one] using nonprincipal_pair u_prime v_prime.not_isUnit u_ndvd_v
    (one_ne_zero (α := O))

theorem first_not_log : ¬LogResolution I P.down := fun h ↦ first_fails h.principal.invertible

theorem radical_log : LogResolution (AnalyticGeometry.radical I) P.down := by
  rw [radical_I]
  refine resolve_of_steps (analytic_support _ coherent_J.1)
    (by rw [support_J];exact P.modification.downstairs) P.smooth
    (P.step (support_J.ge rfl)) ⟨reduced_invertible,?_⟩
  have hs := (exceptional_snc P.center).2
  rw [single_support] at hs
  rw [support_J]
  exact hs

theorem snc {D : Cartier.Divisor Q.up.object} (hd : DefinesIdeal I₂ D) :
    HasSNC (toWeil Q.smooth D) := by
  apply (snc_iff Q.smooth ((effective_compare Q.smooth D).mp hd.choose)).mpr
  constructor
  · rw [support_divisor hd]
    exact normal
  intro B hb p hp
  refine ⟨1,?_⟩
  rcases contributes hd hb with rfl|rfl
  · exact smooth p hp
  exact smooth_exceptional Q.center p hp

theorem second_log : LogResolution I π := by
  obtain ⟨D,hd,_⟩ := invertible_iff_cartier.mp second_invertible
  have hh : DefinesIdeal I₂ D := hd
  refine resolve_of_steps (analytic_support _ coherent_I.1)
    (by rw [support_I];exact modification.downstairs) Q.smooth
    (n := 2) (by rw [support_I]; exact stages) ⟨second_invertible,?_⟩
  rw [← extend_support]
  exact (hh.support Q.smooth).symm ▸ (snc hh).2

theorem weighted_divisor :
    ∃! D : Cartier.Divisor Q.up.object, DefinesIdeal I₂ D ∧
      toWeil Q.smooth D = single E₁ + (2 : ℤ) • single E₂ ∧ HasSNC (toWeil Q.smooth D) := by
  obtain ⟨D,hd,_⟩ := invertible_iff_cartier.mp second_invertible
  exact ⟨D,⟨hd,divisor_eq hd,snc hd⟩,fun _ he ↦ he.1.unique hd⟩

theorem example_2_74 :
    ¬ LogResolution I P.down ∧ LogResolution I π ∧ LogResolution (AnalyticGeometry.radical I) P.down :=
  ⟨first_not_log,second_log,radical_log⟩

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
