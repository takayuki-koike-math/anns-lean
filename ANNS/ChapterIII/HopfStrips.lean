module

public import ANNS.ChapterIII.HopfShell

/-! # ANNS III.2.129. Open slices for the action of the cyclic group -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

def projection (ha : 0 < a) (hb : a < 1) : P → Space ha hb :=
  Quotient.mk (Setoid.ker (orbitMap ha hb))

theorem projection_open : IsOpenMap (projection ha hb) := by
  have h : IsOpenMap cylinder :=
    (Homeomorph.refl S).isOpenMap.prodMap circleCover_covering.isOpenMap
  have e : projection ha hb = (homeo ha hb).symm ∘ (orbitMap ha hb) := by
    ext1 p
    exact ((homeo ha hb).symm_apply_apply (projection ha hb p)).symm
  rw [e]
  exact (homeo ha hb).symm.isOpenMap.comp (h.comp (chart ha hb).symm.isOpenMap)

theorem projection_continuous : Continuous (projection ha hb) := continuous_quot_mk

def shift (ha : 0 < a) (k : ℤ) : C(P,P) where
  toFun x := ⟨a^k • x.val, smul_ne_zero (zpow_ne_zero _ ha.ne') x.property⟩
  continuous_toFun := (show Continuous (fun x : P ↦ a^k • x.val) by fun_prop).subtype_mk _

theorem projection_shift (k : ℤ) (x : P) :
    projection ha hb (shift ha k x) = projection ha hb x :=
  ((orbit_iff ha hb _ _).mpr ⟨k,rfl⟩).symm

def strip (p : P) := height ha hb ⁻¹' Ioo (height ha hb p - 1/2) (height ha hb p + 1/2)

theorem strip_open (p : P) : IsOpen (strip ha hb p) :=
  isOpen_Ioo.preimage (height ha hb).continuous

theorem strip_mem (p : P) : p ∈ strip ha hb p :=
  ⟨sub_lt_self _ (by norm_num),lt_add_of_pos_right _ (by norm_num)⟩

theorem strip_inj (p : P) : InjOn (projection ha hb) (strip ha hb p) := by
  rintro x ⟨xl,xu⟩ y ⟨yl,yu⟩ h
  obtain ⟨k,hk⟩ := (orbit_iff ha hb x y).mp h
  have hh := height_step ha hb x y k hk
  have h₁ : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have h₂ : k < 1 := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  rw [show k = 0 by omega,zpow_zero,one_smul] at hk
  exact Subtype.ext hk.symm

def slice (p : P) : OpenPartialHomeomorph P (Space ha hb) := by
  let : Nonempty P := ⟨p⟩
  exact OpenPartialHomeomorph.ofContinuousOpen ((strip_inj ha hb p).toPartialEquiv _ _)
    (projection_continuous ha hb).continuousOn (projection_open ha hb) (strip_open ha hb p)

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
