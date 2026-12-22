module

public import ANNS.ChapterIII.KazamaLimit

/-! # ANNS III.2.200. Puncturing induces an isomorphism, and both isomorphisms are given by the constant Laurent coefficient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS
open scoped Topology
open Oka.Grauert.Laurent
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
variable {U V : Opens ℂ}
open Topology
open scoped UniformConvergence
variable {W : Opens ℂ} {r s : ℝ}

variable (hu : ‖u‖ = 1)

def forgetCentre (i : Radii) : stage hu false i →ₗ[ℂ] stage hu true i :=
  (res _ _ (delete_zero (size i))).toLinearMap

theorem forget_commutes (i j : Radii) (k : i ≤ j) (x : stage hu false i) :
    forgetCentre hu j (transition hu false i j k x) =
      transition hu true i j k (forgetCentre hu i x) :=
  (res_comp _ _ _ (narrow false (size_mono k)) (delete_zero (size j)) x).trans
    (res_comp _ _ _ (delete_zero (size i)) (narrow true (size_mono k)) x).symm

def puncture : Limit hu false →ₗ[ℂ] Limit hu true :=
  Module.DirectLimit.lift ℂ Radii (stage hu false) (transition hu false)
    (fun i => (leg hu true i).comp (forgetCentre hu i)) (by
      intro i j k x
      rw [LinearMap.comp_apply,forget_commutes,leg_res]
      rfl)

theorem puncture_leg (i : Radii) (x : stage hu false i) :
    puncture hu (leg hu false i x) = leg hu true i (forgetCentre hu i x) :=
  Module.DirectLimit.lift_of _ _ x

theorem puncture_constant (c : ℂ) :
    puncture hu (constantLeg hu false c) = constantLeg hu true c := by
  let i := index (r:=1) zero_lt_one
  rw [← leg_const hu false i,puncture_leg,← leg_const hu true i]
  exact congrArg (leg hu true i) (res_const _ _ (delete_zero (size i)) c)

variable (d : Bound u)

theorem iso_constant (b : Bool) (c : ℂ) : limitIso hu b d (constantLeg hu b c) = c :=
  (limitIso hu b d).apply_symm_apply c

theorem iso_coefficient (b : Bool) (i : Radii) (f : Space (disc b (size i))) :
    limitIso hu b d (leg hu b i (proj (stable_disc hu b (size i)) f)) = coefficient f := by
  obtain ⟨s,p,t,e⟩ := shrink hu d (size_pos i) f
  have k : i ≤ index p := t.le
  have h : transition hu b i (index p) k (proj (stable_disc hu b (size i)) f) =
      scalarAt hu b (index p) (coefficient f) := e
  rw [← leg_res hu b i (index p) k,h,leg_const,iso_constant]

theorem iso_puncture (x : Limit hu false) :
    limitIso hu true d (puncture hu x) = limitIso hu false d x := by
  obtain ⟨c,rfl⟩ := constant_surjective hu false d x
  rw [puncture_constant,iso_constant,iso_constant]

theorem puncture_bijective (h : Bound u) : Bijective (puncture hu) := by
  constructor
  · intro x y e
    apply (limitIso hu false h).injective
    rw [← iso_puncture,← iso_puncture,e]
  intro y
  obtain ⟨c,rfl⟩ := constant_surjective hu true h y
  exact ⟨_,puncture_constant hu c⟩

def punctureIso (h : Bound u) : Limit hu false ≃ₗ[ℂ] Limit hu true :=
  LinearEquiv.ofBijective _ (puncture_bijective hu h)

end ANNS.ChapterIII.Kazama
