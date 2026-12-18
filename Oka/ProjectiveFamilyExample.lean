module

public import Oka.ProjectiveFamilyThick

/-! Families with arbitrary jumps, failure of base change and explicit dimensions including the higher infinitesimal fibres. -/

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
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


theorem support_one (hd : D.Finite) (he : D.Nonempty) (hn : 1 < D.ncard) :
    moduleSupport (directImage b D 1) = {b} := by
  ext p
  have hc := coherent_J b D hd
  have hv := support_or_torsion plane family (J b D) 1 totalAtlas (regular_J b D)
    (supported_J b D) hc p
  have hb := (comparison_equiv plane family (J b D) 1 totalAtlas (regular_J b D) p).mp
    (base_change_higher b D hd 0 p)
  simp only [hb,not_true_eq_false,or_false] at hv
  change numbers plane family (J b D) 1 p ≠ 0 ↔ _ at hv
  rw [show numbers plane family (J b D) 1 p = _ from H_one b D hd he p] at hv
  rw [← hv,Set.mem_singleton_iff]
  split
  · exact iff_of_true (by omega) ‹p = b›
  · exact iff_of_false (not_not.mpr rfl) ‹p ≠ b›

/-- Fix the map, the marked base point and the relative dimension. Only the
coherent coefficient ideal varies. The comparison fails in degree zero
exactly when the jump is positive and we are on the distinguished fibre. -/
theorem every_jump (b : Base) (k : ℕ) :
    ∃ M : SheafOfModules.{0} A.R, Coherent A.R M ∧
      (∀ p, Parameter.Regular family M (plane.parameter p)) ∧
      (∀ q, Coherent B.R (Parameter.image family M q)) ∧
      (∀ p, actual plane family M 0 p = if p = b then k+1 else 1) ∧
      (∀ p, actual plane family M 1 p = if p = b then k else 0) ∧
      (∀ q p, actual plane family M (q+2) p = 0) ∧
      (∀ p, FibreComparison plane family M 0 totalAtlas p ↔ p ≠ b ∨ k = 0) ∧
      (∀ q p, FibreComparison plane family M (q+1) totalAtlas p) ∧
      (∀ p, FreeNear (Parameter.image family M 0) p 1) ∧
      (∀ q, IsZero (Parameter.image family M (q+2))) ∧
      Parameter.times (unthick B) (Parameter.image family M 1) (plane.parameter b) = 0 ∧
      Module.finrank ℂ (ComplexStalk.G plane.atlas.scalars (Parameter.image family M 1) b) = k ∧
      (∀ m, actualThick plane family M 0 b (m+1) = m+1+k) ∧
      (∀ m, actualThick plane family M 1 b (m+1) = k) := by
  have hi := Set.infinite_range_of_injective (phi_open false).injective
  obtain ⟨F,_,hF⟩ := hi.exists_subset_card_eq (k+1)
  let E := (F : Set Sphere)
  have hd : E.Finite := F.finite_toSet
  have he : E.Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hn : E.ncard = k+1 := (ncard_coe_finset F).trans hF
  have hc := coherent_J b E hd
  refine ⟨J b E,hc,regular_J b E,fun q => Curve.coherent plane family (J b E) q totalAtlas
    (supported_J b E) hc,?_,?_,?_,?_,base_change_higher b E hd,free_direct b E hd,
    zero_higher b E hd,killed b E 0,?_,?_,?_⟩
  · intro p
    rw [H_actual,H_zero b E hd he,hn]
  · intro p
    rw [H_actual,H_one b E hd he,hn,Nat.add_sub_cancel]
  · intro q p
    exact (H_actual b E _ p).trans (H_higher b E hd q p)
  · intro p
    rw [base_change_zero b E hd he,hn]
    exact or_congr Iff.rfl (show k + 1 ≤ 1 ↔ k = 0 by omega)
  · exact (multiplicity b E hd he).trans (by omega)
  · intro m
    rw [thick_zero b E hd he,ite_eq_left rfl,hn,Nat.add_sub_cancel]
  · intro m
    rw [thick_one b E hd he,ite_eq_left rfl,hn,Nat.add_sub_cancel]

end Oka.Grauert.ProjectiveFamily
