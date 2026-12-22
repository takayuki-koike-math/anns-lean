module

public import ANNS.ChapterIII.OhsawaAbsorption

/-! # ANNS III.2.192. A quantitative lower bound near a regular zero locus using I.8.1. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {T : E → F} {L : E → ℝ} {w : E}

theorem lower_on_constraint (d : Defining.Near ⊤ T w) (l : ContDiffAt ℝ 1 L w)
    (p : ∀ᶠ y in 𝓝 w, T y = 0 → 0 ≤ L y)
    (r : Surjective (fderiv ℝ T w)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 w, -C * ‖T y‖ ≤ L y := by
  by_cases hw : T w = 0
  case neg =>
    let C := (|L w|+1) / ‖T w‖
    have a := norm_pos_iff.mpr hw
    have u : -C * ‖T w‖ < L w := by
      rw [neg_mul,show C * ‖T w‖ = |L w|+1 from div_mul_cancel₀ _ a.ne']
      linarith [neg_le_abs (L w)]
    exact ⟨C,by unfold C; positivity,
      ((continuousAt_const.mul d.self_of_nhds.continuousAt.norm).eventually_lt
        l.continuousAt u).mono fun _ hy => hy.le⟩
  obtain ⟨U,t,o,h⟩ := mem_nhds_iff.mp d
  have b : ContDiffOn ℝ ∞ T U := fun y hy => (t hy).contDiffWithinAt
  obtain ⟨e,m,_,z,k,_,s⟩ := ANNS.SubmersionCoordinates.exists_normalForm o b h r
  have mz := e.map_source m
  have a := s.contDiffAt (e.open_target.mem_nhds mz)
  have l' : ContDiffAt ℝ 1 L (e.symm (e w)) := by rwa [e.left_inv m]
  obtain ⟨C,V,i,j⟩ := (l'.comp (e w) (a.of_le (by simp))).exists_lipschitzOnWith
  let R := fun y => ((0:F),(e y).2)
  have re : Tendsto R (𝓝 w) (𝓝 (e w)) := by
    have u : e w = ((0:F),(e w).2) := by rw [z];rfl
    conv_rhs => rw [u]
    exact tendsto_const_nhds.prodMk_nhds (e.continuousAt m).snd
  have rp : Tendsto (e.symm ∘ R) (𝓝 w) (𝓝 w) := by
    simpa only [e.left_inv m] using (e.continuousAt_symm mz).tendsto.comp re
  refine ⟨C,C.coe_nonneg,?_⟩
  filter_upwards [e.open_source.mem_nhds m,(e.continuousAt m).preimage_mem_nhds i,
    re i,re (e.open_target.mem_nhds mz),rp.eventually p] with y hy yi vi rt hp
  have nr : T (e.symm (R y)) = 0 := by
    have g := k (e.symm (R y))
    rw [e.right_inv rt,hw,sub_zero] at g
    exact g.symm
  have v := j.dist_le_mul (e y) yi (R y) vi
  simp only [Function.comp_apply,e.left_inv hy,Prod.dist_eq,R,k y,hw,sub_zero,
    dist_self,dist_zero_right,max_eq_left (norm_nonneg _),Real.dist_eq] at v
  rw [neg_mul]
  exact (abs_le.mp v).1.trans (sub_le_self _ (hp nr))

end ANNS.ChapterIII.Ohsawa.Hartogs

