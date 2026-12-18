module

public import Oka.ProjectiveFamilyFailure

/-! Prescribe the exceptional base point and any positive defect, keeping all fibres infinite and the proper morphism flat. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
open AnalyticSpace ComplexStalk


theorem marks_of_size (d : ℕ) : ∃ D : Set Sphere, D.Finite ∧ D.ncard = d := by
  have hi := Set.infinite_range_of_injective (phi_open false).injective
  obtain ⟨F,_,hF⟩ := hi.exists_subset_card_eq d
  exact ⟨F,F.finite_toSet,(ncard_coe_finset F).trans hF⟩

theorem every_failure (b : Base) (d : ℕ) (hd : 0 < d) :
    ∃ (D : Set Sphere) (a : D.Finite), D.ncard = d + 1 ∧
      IsProperMap (thickMap b D a).base ∧
      (∀ x, BaseChange.FlatAt (thickMap b D a) x) ∧
      (∀ p, (Fiber (thickMap b D a).base p).Infinite) ∧
      IsSteinFactorization (thickMap b D a) (firstMapThick b D a) (lastMapThick b D a) ∧
      (∀ p, IsIso (fibreComparison b D a p) ↔ p ≠ b) ∧
      Epi (fibreComparison b D a b) ∧ ¬ Mono (fibreComparison b D a b) ∧
      Mono (specialMap b D b) ∧ ¬ Epi (specialMap b D b) ∧
      Module.finrank ℂ (specialCokernel b D b) = d := by
  obtain ⟨D,a,t⟩ := marks_of_size (d+1)
  have e : D.Nonempty := (Set.ncard_pos a).mp (by omega)
  have l : 1 < D.ncard := by omega
  refine ⟨D,a,t,(marked_factorization b D a).source_proper,thick_flat_at b D a,
    infinite_marked b D a,marked_factorization b D a,fun p => ?_,fibre_epi b D a b,
    fibre_not_mono b D a l,comparison_mono b D a b,?_,?_⟩
  · rw [fibre_iso b D a e p,or_iff_left (not_le.mpr l)]
  · exact fun h => ((ideal_epi b D a e b).mp h).elim (fun i => i rfl) (not_le.mpr l)
  rw [defect_rank b D a e b,ite_eq_left rfl,t,Nat.add_sub_cancel]

theorem point_not_flat (b : Base) : ¬ BaseChange.FlatAt (atPoint b) star := by
  obtain ⟨D,a,t⟩ := marks_of_size 2
  exact not_flat_point b D a (by omega)
end Oka.Grauert.ProjectiveFamily
