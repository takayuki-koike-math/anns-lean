module

public import ANNS.ChapterI.GreeneLocalDirections
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Local harmonic germs with any prescribed differential
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

def covectors (P : Divergence n) (U : Set (Chart n)) (x : Chart n) (hx : x ∈ U)
    (h : P.Good U) (ho : IsOpen U) : Submodule ℝ (Module.Dual ℝ (Chart n)) where
  carrier := {L | ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
    ∃ f : Chart n → ℝ,ContDiffOn ℝ ∞ f V ∧ EqOn (P.delta f) 0 V ∧
      (fderiv ℝ f x).toLinearMap = L}
  zero_mem' := by
    refine ⟨U,?_,hx,Subset.rfl,fun _ ↦ 0,contDiffOn_const,?_,?_⟩
    · exact ho
    · rw [delta_const]; exact fun _ _ ↦ rfl
    · simp
  add_mem' := by
    rintro L B ⟨V,ho',hx',hv,f,hf,he,rfl⟩ ⟨W,hw,hx'',hw',g,hg,he',rfl⟩
    have hs : V ∩ W ⊆ U := inter_subset_left.trans hv
    have hf' := hf.mono (inter_subset_left (t := W))
    have hg' := hg.mono (inter_subset_right (s := V))
    refine ⟨V ∩ W,ho'.inter hw,⟨hx',hx''⟩,hs,fun y ↦ f y + g y,hf'.add hg',?_,?_⟩
    · intro y hy
      rw [(h.mono hs).delta_add (ho'.inter hw) hf' hg' hy,he hy.1,he' hy.2]
      simp
    · have hd := ((hf.contDiffAt (ho'.mem_nhds hx')).differentiableAt (by simp)).hasFDerivAt
      have hd' := ((hg.contDiffAt (hw.mem_nhds hx'')).differentiableAt (by simp)).hasFDerivAt
      exact congrArg ContinuousLinearMap.toLinearMap (hd.add hd').fderiv
  smul_mem' := by
    rintro r L ⟨V,hw,hx',hv,f,hf,he,rfl⟩
    refine ⟨V,hw,hx',hv,fun y ↦ r * f y,contDiffOn_const.mul hf,?_,?_⟩
    · intro y hy
      rw [(h.mono hv).delta_scale hw hf _ hy,he hy]
      simp
    · rw [fderiv_const_mul ((hf.contDiffAt (hw.mem_nhds hx')).differentiableAt (by simp))]
      rfl

theorem Good.prescribe (h : P.Good U) (ho : IsOpen U) (hx : x ∈ U)
    (L : Module.Dual ℝ (Chart n)) : ∃ V : Set (Chart n),IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∃ f : Chart n → ℝ,ContDiffOn ℝ ∞ f V ∧ EqOn (P.delta f) 0 V ∧
        (fderiv ℝ f x).toLinearMap = L := by
  let A := covectors P U x hx h ho
  have ha : A.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun v hv ↦ ?_
    change v = 0
    by_contra hne
    obtain ⟨V,hV,hx',hs,f,hf,he,hn⟩ := h.direction ho hx hne
    exact hn ((Submodule.mem_dualCoannihilator v).mp hv (fderiv ℝ f x).toLinearMap
      ⟨V,hV,hx',hs,f,hf,he,rfl⟩)
  change L ∈ A
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := A),ha,Submodule.dualAnnihilator_bot]
  exact Submodule.mem_top

end Divergence

end ANNS.GreeneWu
