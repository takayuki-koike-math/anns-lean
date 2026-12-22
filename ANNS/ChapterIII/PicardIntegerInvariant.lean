module

public import ANNS.ChapterIII.PicardTorusTheorem

/-! # ANNS III.2, (197). Every integral homomorphism on Pic vanishes on Pic⁰ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Picard
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO

theorem divisible_vanish {V : Type} [AddCommGroup V] [Module ℂ V] (f : V →+ ℤ) (x : V) :
    f x = 0 := by
  by_contra hn
  let a := |f x| + 1
  have ha : 0 < a := by unfold a; positivity
  have hc : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd : a ∣ f x := by
    let y := (a:ℂ)⁻¹ • x
    refine ⟨f y,?_⟩
    have he : a • y = x := by
      rw [← Int.cast_smul_eq_zsmul ℂ]
      exact smul_inv_smul₀ hc x
    calc
      f x = f (a • y) := congrArg f he.symm
      _ = a * f y := by rw [map_zsmul,zsmul_eq_mul,Int.cast_id]
  have hd' : a ∣ |f x| := by
    rcases le_total 0 (f x) with hp|hp
    · rwa [abs_of_nonneg hp]
    rw [abs_of_nonpos hp]
    exact dvd_neg.mpr hd
  have hle := Int.le_of_dvd (abs_pos.mpr hn) hd'
  exact (lt_add_one (|f x|)).not_ge hle

variable (h : IsComplexSpace R) (f : Classes R →+ ℤ)

theorem trivial_on_kernel {M : Classes R} (hM : M ∈ Pic0 h) : f M = 0 := by
  obtain ⟨x,rfl⟩ := (c1_iff h M).mp hM
  exact divisible_vanish (f.comp (toPic h)) x

theorem topological_invariant {M N : Classes R} (he : Picard.forget h M = Picard.forget h N) :
    f M = f N := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply trivial_on_kernel h
  rw [definition_2_137,map_sub,(c1_eq_iff h _ _).mpr he,sub_self]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex