module

public import Oka.ExceptionalIdeal
public import Oka.ProjectiveFamilyObstruction
public import Oka.SteinCriterion

/-! A numerical example on a noncompact surface. Germs on one fibre compute H¹ for the marked point ideals on the projective-line family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve Serre
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere)
variable (hd : D.Finite) (he : D.Nonempty)

theorem base_stein : IsStein B :=
  affine_subspace_stein isClosed_univ (fun p _ => Second.AnalyticSetAt.full p)

include hd in
theorem vanish_higher (q : ℕ) : Subsingleton ((under (J b D)).H (q+2)) :=
  (Leray.vanishing_iff _ family totalAtlas plane.atlas base_stein (supported_J b D)
    (coherent_J b D hd)).mpr (zero_higher b D hd q)

include hd he in
theorem supported_first : PointSupported b (directImage b D 1) := by
  intro p hp
  have hv := support_or_torsion plane family (J b D) 1 totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) p
  have hb := (comparison_equiv plane family (J b D) 1 totalAtlas (regular_J b D) p).mp
    (base_change_higher b D hd 0 p)
  simp only [hb,not_true_eq_false,or_false] at hv
  have hn : numbers plane family (J b D) 1 p ≠ 0 := hv.mpr hp
  rw [show numbers plane family (J b D) 1 p = _ from H_one b D hd he p] at hn
  exact Classical.byContradiction fun h => hn (ite_eq_right (show p ≠ b from h))

def globalIso (hd : D.Finite) (he : D.Nonempty) :
    let _ := complexModule totalAtlas.scalars (J b D) 1
    (under (J b D)).H 1 ≃ₗ[ℂ] ComplexStalk.G plane.atlas.scalars (directImage b D 1) b := by
  have eq : (pull family.σ ⊤).comp plane.atlas.scalars = totalAtlas.scalars :=
    projection.scalars totalAtlas plane.atlas
  let _ := complexModule totalAtlas.scalars (J b D) 1
  let _ := sectionsModule plane.atlas.scalars (directImage b D 1)
  have e := Leray.comparison family totalAtlas plane.atlas base_stein (supported_J b D)
    (coherent_J b D hd) plane.atlas.scalars 1
  rw [eq] at e
  exact e.trans (ComplexStalk.sectionsEquiv plane.atlas.scalars (supported_first b D hd he))

include hd he in
theorem global_first :
    let _ := complexModule totalAtlas.scalars (J b D) 1
    FiniteDimensional ℂ ((under (J b D)).H 1) ∧
    Module.finrank ℂ ((under (J b D)).H 1) = D.ncard - 1 := by
  let _ := complexModule totalAtlas.scalars (J b D) 1
  let e := globalIso b D hd he
  have := Exceptional.point_finite plane.atlas.scalars (unthick B) plane.atlas rfl
    (Curve.coherent plane family (J b D) 1 totalAtlas (supported_J b D) (coherent_J b D hd))
    (supported_first b D hd he)
  exact ⟨Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective,
    e.finrank_eq.trans (multiplicity b D hd he)⟩
include hd in
theorem global_killed :
    Exceptional.Kills family 1 (J b D) (plane.parameter b) := by
  apply (Exceptional.kills_iff family 1 totalAtlas plane.atlas base_stein (supported_J b D)
    (coherent_J b D hd) _).mpr
  intro x
  have eq := congrArg (fun t : directImage b D 1 ⟶ directImage b D 1 => action t ⊤ x)
    (killed b D 0)
  change ρ B.R (le_refl ⊤) (plane.parameter b) • x = 0 at eq
  rwa [ρ_id] at eq

theorem every_global (k : ℕ) :
    ∃ M : SheafOfModules.{0} A.R, Coherent A.R M ∧
      (let _ := complexModule totalAtlas.scalars M 1
       FiniteDimensional ℂ ((under M).H 1) ∧ Module.finrank ℂ ((under M).H 1) = k) ∧
      Exceptional.Kills family 1 M (plane.parameter b) ∧
      (∀ q, Subsingleton ((under M).H (q+2))) ∧
      (∀ m, actualThick plane family M 1 b (m+1) = k) ∧
      (FibreComparison plane family M 0 totalAtlas b ↔ k = 0) := by
  have hi := Set.infinite_range_of_injective (phi_open false).injective
  obtain ⟨F,_,hF⟩ := hi.exists_subset_card_eq (k+1)
  let E := (F : Set Sphere)
  have hd : E.Finite := F.finite_toSet
  have he : E.Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  have hn : E.ncard = k+1 := (ncard_coe_finset F).trans hF
  have h₁ := global_first b E hd he
  refine ⟨J b E,coherent_J b E hd,⟨h₁.1,h₁.2.trans (by omega)⟩,global_killed b E hd,
    vanish_higher b E hd,?_,?_⟩
  · intro m
    rw [thick_one b E hd he,ite_eq_left rfl,hn,Nat.add_sub_cancel]
  · rw [base_change_zero b E hd he,hn]
    simp only [ne_eq,not_true_eq_false,false_or]
    omega
end Oka.Grauert.ProjectiveFamily
