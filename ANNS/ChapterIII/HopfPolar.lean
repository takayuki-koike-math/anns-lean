module

public import ANNS.ChapterIII.ProjectiveHomologyStep
public import ANNS.ChapterI.TorusCovering

/-! # ANNS III.2.129. Logarithmic polar coordinates on the punctured complex plane of dimension two -/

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

abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev P := ↥({0}ᶜ : Set E)
abbrev S := ↥(sphere (0 : E) 1)

def polar : (S × ℝ) ≃ₜ P :=
  ((Homeomorph.refl S).prodCongr Real.expOrderIso.toHomeomorph).trans
    (homeomorphUnitSphereProd E).symm

theorem polar_val (p : S × ℝ) : (polar p).val = Real.exp p.2 • p.1.val := rfl

def chart (ha : 0 < a) (hb : a < 1) : (S × ℝ) ≃ₜ P :=
  ((Homeomorph.refl S).prodCongr
    (Homeomorph.mulRight₀ (Real.log a) (Real.log_neg ha hb).ne)).trans polar

theorem chart_val (v : S) (x : ℝ) :
    (chart ha hb (v,x)).val = Real.exp (x * Real.log a) • v.val := rfl

theorem translate (v : S) (x : ℝ) (k : ℤ) :
    (chart ha hb (v,x+k)).val = a^k • (chart ha hb (v,x)).val := by
  rw [chart_val,chart_val,smul_smul,add_mul,Real.exp_add,Real.exp_intCast_mul,Real.exp_log ha,mul_comm]

include ha hb in
theorem exists_chart (x : P) : ∃ v : S, ∃ t : ℝ, chart ha hb (v,t) = x := by
  obtain ⟨⟨v,t⟩,h⟩ := (chart ha hb).surjective x
  exact ⟨v,t,h⟩

include ha hb in
theorem free (x : P) (k : ℤ) (h : a^k • x.val = x.val) : k = 0 := by
  obtain ⟨v,t,rfl⟩ := exists_chart ha hb x
  have hh := congrArg Prod.snd ((chart ha hb).injective (Subtype.ext
    ((translate ha hb v t k).trans h)))
  change t + k = t at hh
  exact Int.cast_eq_zero.mp (add_left_cancel (hh.trans (add_zero t).symm))

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
