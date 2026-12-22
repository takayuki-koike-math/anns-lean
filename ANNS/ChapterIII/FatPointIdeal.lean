module

public import ANNS.ChapterIII.PlaneRestriction
public import ANNS.ChapterIII.NonprincipalPair
public import ANNS.ChapterIII.PointIdealPowers
public import ANNS.ChapterIII.ReductionExamples

/-! # ANNS III.2.74. The ideals (x,y²) and (x,y) have the same support and distinct stalks. -/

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

open IsLocalRing

abbrev I : DefiningIdeal plane := pairIdeal plane x₀ (y₀ ^ 2)
abbrev J : DefiningIdeal plane := pairIdeal plane x₀ y₀

theorem coherent_I : I.IsCoherent :=
  DefiningIdeal.generated_coherent _ (example_2_31_i Node.A.manifold).coherent

theorem coherent_J : J.IsCoherent :=
  DefiningIdeal.generated_coherent _ (example_2_31_i Node.A.manifold).coherent

theorem support_J : J.support = {PlaneCusp.origin} := by
  apply Set.ext
  intro (p : H 2)
  rw [J,pair_support]
  change Panel.value Node.A p x₀ = 0 ∧ Panel.value Node.A p y₀ = 0 ↔ p = 0
  rw [axis_value,axis_value]
  exact ⟨fun h ↦ pair_ext h.1 h.2,by rintro rfl;exact ⟨rfl,rfl⟩⟩

theorem support_I : I.support = {PlaneCusp.origin} := by
  rw [← support_J]
  apply Set.ext
  intro (p : H 2)
  rw [I,J,pair_support,pair_support,map_pow,pow_eq_zero_iff (by decide)]

theorem germ_I : I.atPoint PlaneCusp.origin = Ideal.span ({u,v^2} : Set O) := by
  rw [I,pair_stalk,map_pow]

theorem germ_J : J.atPoint PlaneCusp.origin = maximalIdeal O := by
  apply le_antisymm (J.proper_le (support_J.ge rfl))
  rw [J,pair_stalk]
  intro z hz
  have hn : ¬IsUnit (Node.center z) :=
    fun h ↦ hz (by simpa only [RingEquiv.symm_apply_apply] using h.map Node.center.symm)
  obtain ⟨a,b,he⟩ := PlaneCusp.expand hn
  refine Ideal.mem_span_pair.mpr ⟨Node.center.symm a,Node.center.symm b,Node.center.injective ?_⟩
  change Node.center (Node.center.symm a * Node.parameter 0 0 +
    Node.center.symm b * Node.parameter 0 1) = Node.center z
  rw [map_add,map_mul,map_mul,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,
    Node.center_parameter,Node.center_parameter,he]

theorem radical_I : AnalyticGeometry.radical I = J := by
  rw [← nullstellensatz (example_2_31_i Node.A.manifold) I coherent_I.1,support_I]
  apply DefiningIdeal.ext_stalk
  intro p
  by_cases hp : p = PlaneCusp.origin
  · subst p
    rw [germ_J,point_stalk]
  have ha : AnalyticSubset plane {PlaneCusp.origin} :=
    support_I ▸ analytic_support I coherent_I.1
  rw [J.off_support (by rw [support_J]; exact hp),
    DefiningIdeal.off_support _ (by rw [support_vanishing ha];exact hp)]

theorem nonradical : AnalyticGeometry.radical I ≠ I := by
  rw [radical_I]
  intro e
  have hv : v ∈ J.atPoint PlaneCusp.origin := germ_J.ge v_prime.not_isUnit
  rw [e,germ_I] at hv
  exact thickened_axis hv

end FatPoint

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
