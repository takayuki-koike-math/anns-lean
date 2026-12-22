module

public import ANNSUedaBridge.FormalDiscScalars

/-! # ANNS IV.2.10. Everywhere vanishing and nilpotence on the formal point -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalDisc

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

namespace Point
variable (r : ℕ)

abbrev coefficients := Ringed.Sections (space r).space ⊤

theorem no_nilpotents (s : coefficients r) : IsNilpotent s ↔ s = 0 := by
  refine ⟨fun h => (global r).injective ?_,fun h => ⟨1, (pow_one s).trans h⟩⟩
  rw [map_zero]
  exact isNilpotent_iff_eq_zero.mp (h.map (global r))

theorem reduced_ring : nilradical (coefficients r) = ⊥ := by
  ext s
  exact mem_nilradical.trans ((no_nilpotents r s).trans Ideal.mem_bot.symm)

theorem zero_value_not_nilpotent (i : Fin r) :
    fromAmbient r (variableSection r i) ∈ (Intrinsic.ideal (space r)).onOpen ⊤ ∧
    ¬ IsNilpotent (fromAmbient r (variableSection r i)) := by
  rw [all_values_zero,global_coordinate]
  refine ⟨(var_not_nilpotent i).1,fun h => (var_not_nilpotent i).2 ?_⟩
  rw [← global_coordinate]
  exact h.map (global r)

theorem distinct (hr : 0 < r) :
    (Intrinsic.ideal (space r)).onOpen ⊤ ≠ nilradical (coefficients r) := by
  have h := zero_value_not_nilpotent r ⟨0,hr⟩
  intro e
  exact h.2 (mem_nilradical.mp (e ▸ h.1))

theorem principal :
    axes 1 = Ideal.span ({MvPowerSeries.X (0 : Fin 1)} : Set (formalRing 1)) := by
  refine congrArg Ideal.span (Set.ext fun z => ?_)
  change (∃ i : Fin 1, MvPowerSeries.X i = z) ↔ z = MvPowerSeries.X (0 : Fin 1)
  exact ⟨by rintro ⟨i,rfl⟩; exact congrArg MvPowerSeries.X (Subsingleton.elim i 0),
    fun h => ⟨0,h.symm⟩⟩

theorem one_variable :
    (Intrinsic.ideal (space 1)).onOpen ⊤ ≠ ⊥ ∧
    nilradical (coefficients 1) = ⊥ ∧
    ((Intrinsic.ideal (space 1)).onOpen ⊤).map (global 1).toRingHom =
      Ideal.span ({MvPowerSeries.X (0 : Fin 1)} : Set (formalRing 1)) := by
  refine ⟨?_,reduced_ring 1,(map_variables 1).trans principal⟩
  rw [← reduced_ring 1]
  exact distinct 1 (by decide)

end Point

end FormalDisc
end
end ANNS.ChapterIV.JetTopology
