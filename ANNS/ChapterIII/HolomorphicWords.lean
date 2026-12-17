module

public import ANNS.ChapterIII.ZeroDbarForms
public import ANNS.ChapterIII.ExteriorCoordinates

/-! # ANNS III.2.17. The holomorphic exterior power inside mixed exterior algebra. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

open Positivity
open ComplexGeometry.HolBundle.Presentation

def includeHol (n p : ℕ) : (⋀[ℂ]^p (H n)) →ₗ[ℂ] Alg n :=
  (ExteriorAlgebra.map (letter .hol : H n →ₗ[ℂ] Letters n)).toLinearMap.comp
    (⋀[ℂ]^p (H n)).subtype

theorem includeHol_pure (u : Fin p → H n) :
    includeHol n p (exteriorPower.ιMulti ℂ p u) = word .hol u :=
  ExteriorAlgebra.map_apply_ιMulti _ _

theorem includeHol_injective (n p : ℕ) : Function.Injective (includeHol n p) := by
  have h : Function.Injective (letter .hol : H n →ₗ[ℂ] Letters n) := by
    intro v w hv
    funext i
    simpa only [letter,LinearMap.coe_mk,AddHom.coe_mk,Fin.append_left] using
      congrFun hv (Fin.castAdd n i)
  exact (ExteriorAlgebra.map_injective_field (LinearMap.ker_eq_bot.mpr h)).comp
    (⋀[ℂ]^p (H n)).subtype_injective

theorem includeHol_type (v : ⋀[ℂ]^p (H n)) : ofType p 0 (includeHol n p v) := by
  have hv : v ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ p (M := H n))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  unfold ofType
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨u,rfl⟩ := h
    rw [includeHol_pure]
    simpa only [word_zero,mul_one] using pure_mem (1 : ℂ) u (0 : Fin 0 → H n)
  | zero => simp
  | add v w _ _ hv hw => rw [map_add,tmul_add]; exact Submodule.add_mem _ hv hw
  | smul c v _ hv => rw [map_smul,tmul_smul]; exact Submodule.smul_mem _ c hv

theorem includeHol_range {w : Alg n} :
    w ∈ LinearMap.range (includeHol n p) ↔ ofType p 0 w := by
  constructor
  · rintro ⟨v,rfl⟩
    exact includeHol_type v
  · intro h
    let L := (TensorProduct.lid ℂ (Alg n)).toLinearMap
    have hs : forms ℂ n p 0 ≤ (LinearMap.range (includeHol n p)).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,u,v,rfl⟩
      rw [SetLike.mem_coe,Submodule.mem_comap,word_zero,mul_one]
      refine ⟨a • exteriorPower.ιMulti ℂ p u,?_⟩
      rw [map_smul,includeHol_pure]
      exact (TensorProduct.lid_tmul _ _).symm
    have t := hs h
    rw [Submodule.mem_comap] at t
    change TensorProduct.lid ℂ _ (1 ⊗ₜ[ℂ] w) ∈ _ at t
    rwa [TensorProduct.lid_tmul,one_smul] at t

def fromCoordinates (n p : ℕ) : H (n.choose p) →ₗ[ℂ] Alg n :=
  (includeHol n p).comp (Exterior.pack n p).symm.toLinearMap

theorem coordinates_injective (n p : ℕ) : Function.Injective (fromCoordinates n p) :=
  (includeHol_injective n p).comp (Exterior.pack n p).symm.injective

theorem coordinate_iff {w : Alg n} :
    w ∈ LinearMap.range (fromCoordinates n p) ↔ ofType p 0 w := by
  rw [← includeHol_range]
  exact ⟨by rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩,by
    rintro ⟨v,rfl⟩
    exact ⟨Exterior.pack n p v,congrArg (includeHol n p)
      ((Exterior.pack n p).symm_apply_apply v)⟩⟩

end ANNS.ChapterIII.Bidegree.WithFrame
