module

public import ANNS.ChapterIII.ProjectiveProjection

/-! # ANNS III.2.128. Contracting the last homogeneous coordinate over the punctured chart -/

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

def scale (t : ℂ) (p : puncture n) : puncture n :=
  vec (p.val.rep.1,t * p.val.rep.2) p.property

theorem scale_vec (v : H n × ℂ) (h : v.1 ≠ 0) (t : ℂ) :
    scale t (vec v h) = vec (v.1,t*v.2) h := by
  let h₀ : v ≠ 0 := fun e ↦ h (congrArg Prod.fst e)
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h₀
  apply Subtype.ext
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  have he := congrArg Prod.fst hc
  refine ⟨c.val,Prod.ext he ?_⟩
  change c.val * (t*v.2) = t * (Projectivization.mk ℂ v h₀).rep.2
  rw [← hc,mul_left_comm]
  rfl

theorem continuous_scale (n : ℕ) : Continuous (fun p : ℂ × puncture n ↦ scale p.1 p.2) := by
  apply ((IsOpenQuotientMap.id.prodMap (quot_open n)).isQuotientMap.continuous_iff).mpr
  let f := fun p : ℂ × Vectors n ↦ (p.2.val.val.1,p.1*p.2.val.val.2)
  have he : (fun p : ℂ × puncture n ↦ scale p.1 p.2) ∘ Prod.map id (quotientMap n)
      = fun p : ℂ × Vectors n ↦ vec (f p) (vector_ne p.2) :=
    funext fun p ↦ scale_vec _ (vector_ne p.2) p.1
  rw [he]
  have hc : Continuous f := by unfold f; fun_prop
  exact (Projectivization.continuous_mk hc
    (fun p e ↦ vector_ne p.2 (congrArg Prod.fst e))).subtype_mk _

theorem proj_embed (p : ℙ ℂ (H n)) : proj (embed p) = p := by
  induction p using Projectivization.ind with | h v hv =>
  exact proj_vec (v,0) hv

def retract (n : ℕ) : puncture n ≃ₕ ℙ ℂ (H n) where
  toFun := ⟨proj,continuous_proj n⟩
  invFun := ⟨embed,continuous_embed n⟩
  left_inv := by
    refine ⟨⟨⟨fun z ↦ scale (z.1.val : ℂ) z.2,(continuous_scale n).comp
      ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
        continuous_snd)⟩,?_,?_⟩⟩
    · intro p
      apply Subtype.ext
      change (scale ((0 : ℝ):ℂ) p).val = hyperplaneInclusion (proj p)
      rw [Complex.ofReal_zero,scale,zero_mul]
      rfl
    · intro p
      apply Subtype.ext
      change (scale ((1 : ℝ):ℂ) p).val = p.val
      rw [Complex.ofReal_one,scale,one_mul]
      exact Projectivization.mk_rep p.val
  right_inv := by
    have h : (⟨proj,continuous_proj n⟩ : C(puncture n,ℙ ℂ (H n))).comp
        (⟨embed,continuous_embed n⟩ : C(ℙ ℂ (H n),puncture n)) = ContinuousMap.id _ :=
      ContinuousMap.ext proj_embed
    rw [h]

end ANNS.ChapterIII.ProjectiveTopology
