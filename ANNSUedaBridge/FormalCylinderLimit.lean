module

public import ANNSUedaBridge.FormalCylinderCriterion

/-! # ANNS IV.2.10. Compatible truncations on arbitrary coefficient rings -/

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
namespace FormalCylinder

open Oka Oka.HolGerm Oka.Grauert.Coordinate
open FormalDisc FormalPrinciple.Change Tower
variable {d r n m l : ℕ}

open ANNS.FormalPowerSeries

variable {R : Type} [CommRing R]

theorem jet_eq_iff {s t : PS r R} :
    Tower.take (variablesIdeal (Fin r) R) n s =
      Tower.take (variablesIdeal (Fin r) R) n t ↔
    ∀ a : Index r, a.degree ≤ n → s.coeff a = t.coeff a := by
  rw [Tower.take,Ideal.Quotient.eq,mem_variablesIdeal_pow_iff]
  simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

/-- The truncation is itself a representative of the class. -/
theorem jet_truncated (s : PS r R) (n : ℕ) :
    Tower.take (variablesIdeal (Fin r) R) n (s.truncTotal (n+1)).toMvPowerSeries =
      Tower.take (variablesIdeal (Fin r) R) n s := by
  apply jet_eq_iff.mpr
  intro a e
  exact MvPowerSeries.coeff_truncTotal s (Nat.lt_succ_of_le e)

theorem total_eq_iff {s t : PS r R} :
    Tower.take (variablesIdeal (Fin r) R) n s =
      Tower.take (variablesIdeal (Fin r) R) n t ↔
    s.truncTotal (n+1) = t.truncTotal (n+1) := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · apply MvPolynomial.ext
    intro a
    rw [MvPowerSeries.coeff_truncTotal_eq_ite,MvPowerSeries.coeff_truncTotal_eq_ite]
    split
    · exact jet_eq_iff.mp h a (by omega)
    · rfl
  · rw [← jet_truncated s n,← jet_truncated t n,h]

theorem compatible_coeff (t : Limit (variablesIdeal (Fin r) R)) (u : ℕ → PS r R)
    (h : ∀ n, Tower.take _ n (u n) = level _ n t) (a : Index r) (hn : a.degree ≤ n) :
    (u a.degree).coeff a = (u n).coeff a := by
  apply (jet_eq_iff (n:=a.degree)).mp _ a (le_refl _)
  rw [h,← compat t hn,← h n]
  rfl

/-- The inverse takes each coefficient at its first visible level. -/
theorem complete_series (r : ℕ) (R : Type) [CommRing R] :
    Bijective (Tower.of (variablesIdeal (Fin r) R)) := by
  constructor
  · intro s t e
    refine MvPowerSeries.ext fun a => ?_
    exact (jet_eq_iff (n:=a.degree)).mp (congrArg (level _ a.degree) e) a le_rfl
  intro t
  choose u hu using fun n => Ideal.Quotient.mk_surjective (level _ n t)
  let s : PS r R := fun a => (u a.degree).coeff a
  refine ⟨s,Tower.ext fun n => ?_⟩
  exact ((jet_eq_iff (n:=n) (s:=s) (t:=u n)).mpr (compatible_coeff t u hu)).trans (hu n)

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
