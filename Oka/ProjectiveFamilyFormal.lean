module

public import Oka.ProjectiveFamilyExample
public import Oka.CurveFormalCriterion

/-! For the jumping projective-line family, every positive gap removes precisely the nonextendable classes. -/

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


open FormalFibre

theorem extending_zero (hd : D.Finite) (p : Base) (n : ℕ) :
    extending plane family (J b D) 0 p n = n := by
  have hc := coherent_J b D hd
  rw [extending_formula plane family (J b D) 0 totalAtlas (regular_J b D)
    (supported_J b D) hc,rank_zero b D hd,mul_one,
    correction_zero plane family (J b D) 0 (excess_zero plane family (J b D) (regular_J b D) p)
      (Curve.coherent plane family (J b D) 0 totalAtlas (supported_J b D) hc),add_zero]

theorem restriction_zero (hd : D.Finite) (he : D.Nonempty) (p : Base) (k n : ℕ) :
    restrictionRank plane family (J b D) 0 p (k+1) n = n := by
  have e := restriction_formula plane family (J b D) 0 totalAtlas (regular_J b D)
    (supported_J b D) (coherent_J b D hd) p (k+1) n
  rw [extending_zero b D hd,correction_one b D hd he,
    show k+1+n = k+n+1 by omega,correction_one b D hd he] at e
  exact Nat.add_right_cancel e

theorem restriction_higher (hd : D.Finite) (q : ℕ) (p : Base) (k n : ℕ) :
    Function.Surjective (restriction plane family (J b D) (q+1) p k n) :=
  onto_restriction plane family (J b D) (q+1) totalAtlas (regular_J b D)
    p (base_change_higher b D hd q p) k n

theorem restriction_one (hd : D.Finite) (he : D.Nonempty) (p : Base) (k m : ℕ) :
    Function.Bijective (restriction plane family (J b D) 1 p k (m+1)) := by
  let N (n : ℕ) := level family (J b D) (plane.parameter p) 1 plane.atlas.scalars p n
  have fin (n : ℕ) : FiniteDimensional ℂ ↥(N n) :=
    fibre_finite plane family (J b D) 1 totalAtlas (supported_J b D) (coherent_J b D hd) p n
  have hbig := fin (k+(m+1))
  have hsmall := fin (m+1)
  have eq : Module.finrank ℂ ↥(N (k+(m+1))) = Module.finrank ℂ ↥(N (m+1)) := by
    rw [← add_assoc]
    exact (thick_one b D hd he p (k+m)).trans (thick_one b D hd he p m).symm
  have hs := restriction_higher b D hd 0 p k (m+1)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr hs,hs⟩

theorem one_step (hd : D.Finite) (n : ℕ) :
    extendable family (J b D) (plane.parameter b) 0 plane.atlas.scalars b n =
      (restriction plane family (J b D) 0 b 1 n).range := by
  have e : Principal.Stops (unthick B) plane.atlas.scalars
      (directImage b D 1) b (plane.parameter b) 1 := by
    intro m x _
    rw [pow_one]
    exact LinearMap.congr_fun (stalk_killed b D 0) x
  rw [extendable_eq family _ _ _ _ _ totalAtlas (plane.only b) plane.atlas
    (supported_J b D) (coherent_J b D hd)]
  exact (range_stops family _ _ 0 _ _ totalAtlas (plane.only b) (regular_J b D b) e n).symm

end Oka.Grauert.ProjectiveFamily
