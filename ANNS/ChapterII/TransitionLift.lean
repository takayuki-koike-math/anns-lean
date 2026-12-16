module

public import ANNS.ChapterI.MonoLines
public import ANNS.ChapterI.LineAverage
public import ANNS.ChapterII.HolomorphicExponential
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Mini-Exercise II.3.88(ii). Lifting the flat character and splitting its logarithm -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open Function Set
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData.Flat

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {b : X}
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

/-- The exponential on characters is surjective. The lift is additive on the whole
abelianization, so its values on composable frame changes add without integral errors. -/
theorem lift_monodromy (ρ : Rep b ℂˣ) :
    ∃ σ : Rep b (Multiplicative ℂ), ∀ a, Exp (σ a).toAdd = ρ a := by
  let e : ℂ →ₗ[ℤ] Additive ℂˣ := AnnularExponential.expHom.toIntLinearMap
  have he : Surjective e := by
    intro z
    obtain ⟨w,hw⟩ := exp_surjective z.toMul
    exact ⟨w,congrArg Additive.ofMul hw⟩
  obtain ⟨g,hg⟩ := Module.projective_lifting_property e (induced b ℂˣ (usual b ℂˣ ρ)) he
  let σ : Pi1 X b →* Multiplicative ℂ := {
    toFun a := Multiplicative.ofAdd (g (Hurewicz.map b a).toAdd)
    map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd g.map_zero
    map_mul' a c := by
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd
        (g.map_add (Hurewicz.map b a).toAdd (Hurewicz.map b c).toAdd) }
  refine ⟨(usual b (Multiplicative ℂ)).symm σ, fun a ↦ ?_⟩
  have h := (LinearMap.congr_fun hg (Hurewicz.map b a.unop).toAdd).trans
    (induced_map b ℂˣ (usual b ℂˣ ρ) a.unop)
  exact congrArg Additive.toMul h

variable [LocallyPathConnectedSpace X] [T2Space X] [ParacompactSpace X]

theorem split_suspension (T : PathAtlas b X) (ρ : Rep b ℂˣ) :
    ∃ f : X → X → ℂˣ, (∀ i, ContinuousOn (f i) (T.U i)) ∧
      ∀ i j x, x ∈ T.U i → x ∈ T.U j →
        f i x / f j x = (T.suspension ρ).transition i j x := by
  obtain ⟨σ,hσ⟩ := lift_monodromy ρ
  let a := fun i j x ↦ (σ (frameChange (T.s i x) (T.s j x))).toAdd
  have ha (i j : X) : ContinuousOn (a i j) (T.U i ∩ T.U j) :=
    continuousOn_iff_continuous_domRestrict.mpr ((T.factors_local σ i j).comp
      Multiplicative.toAdd).continuous
  obtain ⟨p,hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ T.U T.opened
    (fun x _ ↦ mem_iUnion.mpr (T.cover x))
  obtain ⟨u,hu,he⟩ := split_additive T.opened hp ha (by
    intro i j k x _ _ _
    apply sub_eq_iff_eq_add.mpr
    unfold a
    exact congrArg Multiplicative.toAdd
      ((congrArg σ (frame_mul (T.s i x) (T.s j x) (T.s k x))).symm.trans (σ.map_mul _ _)))
  refine ⟨fun i x ↦ Exp (u i x),fun i ↦ continuous_Exp.comp_continuousOn (hu i),?_⟩
  intro i j x hi hj
  rw [← exp_sub,he i j x hi hj]
  exact hσ _

end ANNS.ChapterII.Transition
