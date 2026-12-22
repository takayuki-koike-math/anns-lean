module

public import ANNS.ChapterIII.ProjectivePuncture

/-! # ANNS III.2.128. Projecting away from the centre of an affine chart -/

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

def vec (v : H n × ℂ) (h : v.1 ≠ 0) : puncture n :=
  ⟨Projectivization.mk ℂ v (fun e ↦ h (congrArg Prod.fst e)),(mem_puncture _ _).mpr h⟩

def proj (p : puncture n) : ℙ ℂ (H n) :=
  Projectivization.mk ℂ p.val.rep.1 p.property

theorem proj_vec (v : H n × ℂ) (h : v.1 ≠ 0) :
    proj (vec v h) = Projectivization.mk ℂ v.1 h := by
  let h₀ : v ≠ 0 := fun e ↦ h (congrArg Prod.fst e)
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v h₀
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨c.val,congrArg Prod.fst hc⟩

abbrev Vectors (n : ℕ) := ((Projectivization.mk' ℂ :
  {v : H n × ℂ // v ≠ 0} → Ambient n) ⁻¹' puncture n : Set _)

abbrev quotientMap (n : ℕ) : Vectors n → puncture n :=
  (puncture n).restrictPreimage (Projectivization.mk' ℂ)

theorem quot_open (n : ℕ) : IsOpenQuotientMap (quotientMap n) :=
  Projectivization.isOpenQuotientMap_mk'.restrictPreimage _

theorem vector_ne (v : Vectors n) : v.val.val.1 ≠ 0 :=
  (mem_puncture v.val.val v.val.property).mp v.property

theorem continuous_proj (n : ℕ) : Continuous (proj (n := n)) := by
  apply (quot_open n).isQuotientMap.continuous_iff.mpr
  have he : proj ∘ quotientMap n =
      fun v : Vectors n ↦ Projectivization.mk ℂ v.val.val.1 (vector_ne v) :=
    funext fun v ↦ proj_vec _ (vector_ne v)
  rw [he]
  exact Projectivization.continuous_mk
    (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)) _

def embed (p : ℙ ℂ (H n)) : puncture n := by
  refine ⟨hyperplaneInclusion p,?_⟩
  induction p using Projectivization.ind with | h v hv =>
  exact (mem_puncture (v,0) _).mpr hv

theorem continuous_embed (n : ℕ) : Continuous (embed (n := n)) :=
  continuous_hyperplaneInclusion.subtype_mk _

end ANNS.ChapterIII.ProjectiveTopology
