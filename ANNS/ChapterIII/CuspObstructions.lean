module

public import ANNS.ChapterIII.CuspTriplePoint
public import ANNS.ChapterIII.PlaneRestriction

/-! # ANNS III.2.73. The first tangency and the second triple point really violate the intrinsic normal crossing condition. -/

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

open PlanePair Crossings Along

theorem tangency_set : A₁.incl.val.base ⁻¹' S₁ =
    zeros (Along.Family.ofSection plane (x₀ * (y₀ ^ 2 - x₀))) := by
  apply Set.ext
  intro (z : H 2)
  rw [mem_preimage,first_support,mem_union]
  change (A₁.loc z ∈ C₁.val ∨ A₀.center.proj (A₀.first.loc z) = A₀.origin) ↔
    ¬ IsUnit (globalGerm plane z (x₀ * (y₀ ^ 2 - x₀)))
  rw [c₁_uv,A₀.first_exc]
  refine Iff.trans ?_ (plane.germValue_eq_zero z (globalGerm plane z (x₀ * (y₀ ^ 2 - x₀))))
  change _ ↔ Panel.value Node.A z (x₀ * (y₀ ^ 2 - x₀)) = 0
  rw [map_mul,map_sub,map_pow,axis_value,axis_value,mul_eq_zero,sub_eq_zero,or_comm]

theorem tangency_not_normal : ¬NormalAt A₀.up.object S₁ A₁.origin := by
  intro h
  have hn := normal_restrict (R := plane) (x := PlaneCusp.origin) A₁.incl h
  rw [tangency_set] at hn
  apply tangent_defect
  refine (surface_branches (Node.A.modeledAt PlaneCusp.origin) hn u_prime
    (graph_prime (k := 2) (by decide)) (separate 2) ?_ ?_).1
  · change u ∣ atZero (x₀ * (y₀ ^ 2 - x₀))
    rw [map_mul]
    exact dvd_mul_right _ _
  change v ^ 2 - u ∣ atZero (x₀ * (y₀ ^ 2 - x₀))
  rw [map_mul,map_sub,map_pow]
  exact dvd_mul_left _ _

theorem triple_set : A₂.incl.val.base ⁻¹' S₂ =
    zeros (Along.Family.ofSection plane (x₀ * y₀ * (y₀ - x₀))) := by
  apply Set.ext
  intro (z : H 2)
  rw [mem_preimage,second_support,mem_union,mem_union]
  change ((A₂.loc z ∈ C₂.val ∨ A₂.loc z ∈ E₁₂.val) ∨ A₁.center.proj (A₁.second.loc z) = A₁.origin) ↔
    ¬ IsUnit (globalGerm plane z (x₀ * y₀ * (y₀ - x₀)))
  rw [c₂_ab,(e₁₂ z).2,A₁.second_exc]
  refine Iff.trans ?_ (plane.germValue_eq_zero z (globalGerm plane z (x₀ * y₀ * (y₀ - x₀))))
  change _ ↔ Panel.value Node.A z (x₀ * y₀ * (y₀ - x₀)) = 0
  rw [map_mul,map_mul,map_sub,axis_value,axis_value,mul_eq_zero,mul_eq_zero,sub_eq_zero]
  tauto

theorem triple_not_normal : ¬NormalAt A₁.up.object S₂ A₂.origin := by
  intro h
  have hn := normal_restrict (R := plane) (x := PlaneCusp.origin) A₂.incl h
  rw [triple_set] at hn
  have hp := graph_prime (k := 1) (by decide)
  rw [pow_one] at hp
  have e : (Along.Family.ofSection plane (x₀ * y₀ * (y₀ - x₀))).germ PlaneCusp.origin =
      u * v * (v - u) := by
    change atZero _ = _
    rw [map_mul,map_mul,map_sub]
  have ht := (surface_branches (Node.A.modeledAt PlaneCusp.origin) hn u_prime
    v_prime u_ndvd_v (by rw [e]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (by rw [e];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)).2 (v - u) hp
        (by rw [e];exact dvd_mul_left _ _)
  rcases ht with ht|ht
  · exact u_ndvd_v (by simpa only [sub_add_cancel] using dvd_add ht (dvd_refl u))
  exact v_ndvd_u (by simpa only [sub_sub_cancel] using dvd_sub (dvd_refl v) ht)

end Cusp

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
