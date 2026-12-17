module

public import ANNS.ChapterIII.TrivialPresentation
public import ANNS.ChapterIII.ComplexLineAtlas

/-! # ANNS III.2.13. The two holomorphic matrices and multiplication by the coordinate -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

namespace RankJump

open ProductBundle

abbrev L := ProductBundle.bundle Atlas.line 1
abbrev E := ProductBundle.bundle Atlas.line 2

def a (z : ℂ) : H 1 →ₗ[ℂ] H 2 where
  toFun t i := if i = 0 then t 0 else z * t 0
  map_add' t u := by ext i; by_cases h : i = 0 <;> simp [h,mul_add]
  map_smul' c t := by ext i; by_cases h : i = 0 <;> simp [h,mul_left_comm]

def b (_z : ℂ) : H 2 →ₗ[ℂ] H 1 where
  toFun t _ := t 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def multiply (z : ℂ) : H 1 →ₗ[ℂ] H 1 := z • LinearMap.id

theorem a_apply (z : ℂ) (t : H 1) : a z t 0 = t 0 ∧ a z t 1 = z * t 0 :=
  ⟨rfl,rfl⟩

theorem b_apply (z : ℂ) (v : H 2) : b z v 0 = v 1 := rfl

theorem multiply_apply (z : ℂ) (t : H 1) (i : Fin 1) :
    multiply z t i = z * t i := rfl

theorem composition :
    (fun z ↦ (b z).comp (a z)) = multiply := by
  funext z
  apply LinearMap.ext
  intro t
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem a_injective (z : ℂ) : Injective (a z) := by
  intro t u e
  funext i
  rw [Subsingleton.elim i 0]
  exact congrFun e 0

theorem b_surjective (z : ℂ) : Surjective (b z) := by
  intro t
  exact ⟨fun _ ↦ t 0,funext fun i ↦ congrArg t (Subsingleton.elim 0 i)⟩

theorem a_hol : L.IsMap E a := by
  apply ProductBundle.map_iff.mpr
  intro z
  apply good_columns.mpr
  intro j
  apply good_pi.mpr
  intro i
  change Atlas.line.Good (fun y ↦ if i = 0 then _ else y * _) z
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]
    exact good_const _
  · simp only [ite_eq_right hi]
    exact line_good.mpr (analyticAt_id.mul analyticAt_const)

theorem b_hol : E.IsMap L b :=
  ProductBundle.map_iff.mpr fun _ ↦ good_const (b 0).toContinuousLinearMap

theorem multiply_hol : L.IsMap L multiply :=
  ProductBundle.map_iff.mpr fun z ↦ good_columns.mpr fun j ↦
    (line_good.mpr (analyticAt_id (𝕜 := ℂ) (z := z))).smul (good_const (Pi.single j 1))

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
