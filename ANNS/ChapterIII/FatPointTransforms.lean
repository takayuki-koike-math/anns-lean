module

public import ANNS.ChapterIII.FatPointCharts

/-! # ANNS III.2.74. The ideals in all four charts, including the factor t multiplying the point ideal. -/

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

theorem first_left : extendIdeal P.first.incl I₁ = singletonIdeal plane x₀ := by
  rw [I₁,← extend_comp,I,pull_pair,map_pow,uv.1,uv.2]
  exact left_generator (dvd_pow (dvd_mul_right _ _) (by decide))

theorem first_right : extendIdeal Q.incl I₁ = pairIdeal plane (x₀*y₀) (y₀^2) := by
  rw [I₁,← extend_comp,I,pull_pair,map_pow,st.1,st.2]

theorem first_product (z : H 2) :
    (extendIdeal Q.incl I₁).atPoint z =
      Ideal.span {globalGerm plane z y₀} * J.atPoint z := by
  rw [first_right,J,pair_stalk,pair_stalk,map_mul,map_pow,pow_two,
    Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton,
    mul_comm (globalGerm plane z y₀) (globalGerm plane z x₀)]

theorem second_left : extendIdeal Q.first.incl I₂ = singletonIdeal plane (x₀^2*y₀) := by
  rw [I₂,← extend_comp,I,pull_pair,map_pow,ab.1,ab.2,mul_pow]
  exact left_generator (mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide)))

theorem second_right : extendIdeal Q.second.incl I₂ = singletonIdeal plane (y₀^2) := by
  rw [I₂,← extend_comp,I,pull_pair,map_pow,cd.1,cd.2]
  exact right_generator (dvd_mul_left _ _)

theorem reduced_left : extendIdeal P.first.incl J₁ = singletonIdeal plane x₀ := by
  rw [J₁,← extend_comp,J,pull_pair,uv.1,uv.2]
  exact left_generator (dvd_mul_right _ _)

theorem reduced_right : extendIdeal Q.incl J₁ = singletonIdeal plane y₀ := by
  rw [J₁,← extend_comp,J,pull_pair,st.1,st.2]
  exact right_generator (dvd_mul_left _ _)

theorem not_principal : ¬ (I₁.atPoint Q.origin).IsPrincipal := by
  intro h
  have hp := (principal_open (I := I₁) Q.incl PlaneCusp.origin).mpr h
  rw [first_right,pair_stalk,map_mul,map_pow,pow_two] at hp
  have := ((corollary_2_5 Node.A.manifold).2 PlaneCusp.origin).2.1
  exact nonprincipal_pair u_prime v_prime.not_isUnit u_ndvd_v v_prime.ne_zero hp

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
