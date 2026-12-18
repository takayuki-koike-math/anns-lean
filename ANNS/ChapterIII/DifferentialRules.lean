module

public import ANNS.ChapterIII.GermDifferential

/-! # ANNS III.2.52. First derivatives and the ideal of functions annihilated along a tangent vector -/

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

namespace Jacobian

open IsLocalRing Dimension
open scoped ENat

variable {p : D} {S : Set D} {W : Opens D} {r d : ℕ}

theorem diff_zero (p : D) : differential p 0 = 0 := by
  have e : Oka.germAt (fun _ : H n ↦ (0 : ℂ)) p.val analyticAt_const = center p 0 := by
    rw [map_zero]
    rfl
  rw [differential_eq _ _ e,fderiv_const_apply]

theorem diff_add (p : D) (s t : LocalRing (model D) p) :
    differential p (s + t) = differential p s + differential p t := by
  obtain ⟨f,hf,ef⟩ := Oka.exists_germAt_representative (center p s) p.val
  obtain ⟨g,hg,eg⟩ := Oka.exists_germAt_representative (center p t) p.val
  have he : Oka.germAt (fun z ↦ f z + g z) p.val (hf.add hg) = center p (s + t) := by
    rw [map_add,← ef,← eg]
    rfl
  rw [differential_eq _ _ he,differential_eq _ _ ef,differential_eq _ _ eg]
  exact fderiv_fun_add hf.differentiableAt hg.differentiableAt

theorem diff_mul (p : D) (s t : LocalRing (model D) p)
    (ht : t ∈ maximalIdeal (LocalRing (model D) p)) :
    differential p (s * t) = Oka.HolGerm.value (center p s) • differential p t := by
  obtain ⟨f,hf,ef⟩ := Oka.exists_germAt_representative (center p s) p.val
  obtain ⟨g,hg,eg⟩ := Oka.exists_germAt_representative (center p t) p.val
  have he : Oka.germAt (fun z ↦ f z * g z) p.val (hf.mul hg) = center p (s * t) := by
    rw [map_mul,← ef,← eg,Oka.germAt_mul]
  have hz : g p.val = 0 := by
    by_contra h
    apply ht
    have hu : IsUnit (center p t) := by
      rw [← eg,Oka.HolGerm.isUnit_iff_value_ne_zero,Oka.germAt_value]
      exact h
    exact (center p).symm_apply_apply t ▸ hu.map (center p).symm.toRingHom
  rw [differential_eq _ _ he,differential_eq _ _ eg,
    fderiv_fun_mul hf.differentiableAt hg.differentiableAt,hz,
    ← ef,Oka.germAt_value]
  exact (congrArg ((f p.val • fderiv ℂ g p.val) + ·) (zero_smul ℂ (fderiv ℂ f p.val))).trans
    (add_zero _)

def tangentIdeal (p : D) (v : H n) : Ideal (LocalRing (model D) p) where
  carrier := {z | z ∈ maximalIdeal (LocalRing (model D) p) ∧ differential p z v = 0}
  zero_mem' := ⟨Ideal.zero_mem _,by rw [diff_zero]; rfl⟩
  add_mem' := by
    intro z w hz hw
    exact ⟨Ideal.add_mem _ hz.1 hw.1,by rw [diff_add,add_apply,hz.2,hw.2,add_zero]⟩
  smul_mem' := by
    intro z w hw
    refine ⟨Ideal.mul_mem_left _ _ hw.1,?_⟩
    rw [smul_eq_mul,diff_mul p z w hw.1,smul_apply,hw.2,smul_zero]

theorem tangent_zero {v : H n}
    (h : maximalIdeal (LocalRing (model D) p) ≤ tangentIdeal p v) : v = 0 := by
  ext i
  have hi : parameter p i ∈ maximalIdeal (LocalRing (model D) p) := by
    rw [parameter_span]
    exact Ideal.subset_span (Set.mem_range_self i)
  exact (differential_parameter p i v).symm.trans (h hi).2

end Jacobian

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
