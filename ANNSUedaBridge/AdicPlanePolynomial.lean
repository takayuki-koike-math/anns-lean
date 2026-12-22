module

public import ANNSUedaBridge.AdicPlanePull

/-! # ANNS IV.2.20. Finite polynomial representatives valid simultaneously over the entire base -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

open PowerSeries
abbrev Series (A : Opens ℂ) := PowerSeries (Hol A)

def truncation (t : Series A) (n : ℕ) : atlas.Ring (tube A) :=
  ∑ i ∈ Finset.range (n+1), horizontal (coeff i t) * normal A ^ i

theorem truncation_expansion (t : Series A) (n : ℕ) (z : A) :
    expand z (Tower.of _ (germAt R (U:=tube A) (x:=point z) z.property (truncation t n))) =
      ∑ i ∈ Finset.range (n+1), C (atBase z (coeff i t)) * X ^ i := by
  rw [expand_analytic]
  change expansion (evalAxis z (truncation t n)) = _
  rw [truncation,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,horizontal_germ,normal_germ,map_mul,map_pow]
  exact congrArg₂ (· * ·) ((splitAxis ℂ).map_lift _) (congrArg (· ^ i) (splitAxis ℂ).map_parameter)

theorem truncation_coeff (t : Series A) (n : ℕ) (z : A) (m : ℕ) (h : m ≤ n) :
    coeff m (expand z (Tower.of _ (germAt R (U:=tube A) (x:=point z)
      z.property (truncation t n)))) = atBase z (coeff m t) := by
  rw [truncation_expansion,map_sum,Finset.sum_eq_single_of_mem m
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
  · exact (coeff_C_mul_X_pow (atBase z (coeff m t)) m m).trans (ite_eq_left rfl)
  · intro i _ hi
    exact (coeff_C_mul_X_pow (atBase z (coeff i t)) i m).trans (ite_eq_right (Ne.symm hi))

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
