module

public import ANNS.ChapterI.ScalarWedgeIdentities

/-! # A smooth scalar form acts on forms with arbitrary complex coefficients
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

namespace ANNS.ExteriorAction
open ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {p q k : ℕ}

def scalarAction : ℂ →ₗ[ℝ] F →ₗ[ℝ] F :=
  LinearMap.mk₂ ℝ (fun z x ↦ z • x) (fun _ _ _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ smul_assoc _ _ _) (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ smul_comm _ _ _)

theorem algebraic_apply (a : Form E ℂ (Fin p)) (b : Form E F (Fin q)) (v : Fin (p+q) → E) :
    ExteriorProduct.wedgeFinLM scalarAction a.toAlternatingMap b.toAlternatingMap v=
      ∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),σ.out.sign •
        (a (fun i ↦ v (finSumFinEquiv (σ.out (Sum.inl i)))) •
          b (fun j ↦ v (finSumFinEquiv (σ.out (Sum.inr j))))) := by
  change ExteriorProduct.wedge scalarAction a.toAlternatingMap b.toAlternatingMap (v ∘ finSumFinEquiv)=_
  rw [ExteriorProduct.wedge_apply]
  rfl

def act (a : Form E ℂ (Fin p)) (b : Form E F (Fin q)) : Form E F (Fin (p+q)) where
  toAlternatingMap := ExteriorProduct.wedgeFinLM scalarAction a.toAlternatingMap b.toAlternatingMap
  cont := by
    change Continuous (fun v ↦ ExteriorProduct.wedgeFinLM scalarAction
      a.toAlternatingMap b.toAlternatingMap v)
    simp only [algebraic_apply]
    fun_prop

theorem act_apply (a : Form E ℂ (Fin p)) (b : Form E F (Fin q)) (v : Fin (p+q) → E) :
    act a b v=∑ σ : Equiv.Perm.ModSumCongr (Fin p) (Fin q),σ.out.sign •
      (a (fun i ↦ v (finSumFinEquiv (σ.out (Sum.inl i)))) •
        b (fun j ↦ v (finSumFinEquiv (σ.out (Sum.inr j))))) :=
  algebraic_apply a b v

theorem act_natural {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    (L : V →L[ℝ] E) (T : F →L[ℂ] G) (a : Form E ℂ (Fin p)) (b : Form E F (Fin q)) :
    (T.restrictScalars ℝ).compContinuousAlternatingMap ((act a b).compContinuousLinearMap L) =
      act (a.compContinuousLinearMap L)
        ((T.restrictScalars ℝ).compContinuousAlternatingMap (b.compContinuousLinearMap L)) := by
  ext v
  change T (act a b (L ∘ v))=_
  rw [act_apply,act_apply,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def,Units.smul_def,map_zsmul,map_smul]
  rfl

def actLM : Form E ℂ (Fin p) →ₗ[ℂ] Form E F (Fin q) →ₗ[ℂ] Form E F (Fin (p+q)) :=
  LinearMap.mk₂ ℂ act
    (by intros; ext v; simp [act_apply,add_smul,Finset.sum_add_distrib])
    (by
      intro c a b
      ext v
      simp only [act_apply,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [smul_assoc c,smul_comm _ c])
    (by intros; ext v; simp [act_apply,smul_add,Finset.sum_add_distrib])
    (by
      intro c a b
      ext v
      simp only [act_apply,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [smul_comm _ c,smul_comm _ c])

variable [FiniteDimensional ℝ E] [FiniteDimensional ℂ F]

def actCLM : Form E ℂ (Fin p) →L[ℂ] Form E F (Fin q) →L[ℂ] Form E F (Fin (p+q)) := by
  letI := finiteDimensional_form (E := E) (F := ℂ) (κ := Fin p)
  letI := finiteDimensional_form (E := E) (F := F) (κ := Fin q)
  let L : Form E ℂ (Fin p) →ₗ[ℂ] Form E F (Fin q) →L[ℂ] Form E F (Fin (p+q)) :=
    { toFun a := (actLM a).toContinuousLinearMap
      map_add' a a' := by
        apply ContinuousLinearMap.ext
        intro b
        exact congrArg (fun m ↦ m b) (actLM.map_add a a')
      map_smul' z a := by
        apply ContinuousLinearMap.ext
        intro b
        exact congrArg (fun m ↦ m b) (actLM.map_smul z a) }
  exact L.toContinuousLinearMap

def actReal : Form E ℂ (Fin p) →L[ℝ] Form E F (Fin q) →L[ℝ] Form E F (Fin (p+q)) :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Form E F (Fin q)) (Form E F (Fin (p+q))) ℝ ℝ).comp
    ((actCLM (E := E)).restrictScalars ℝ)

theorem smooth {U : Set E} (a : E → Form E ℂ (Fin p)) (b : E → Form E F (Fin q))
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun x ↦ act (a x) (b x)) U := by
  change ContDiffOn ℝ ∞ (fun x ↦ actReal (a x) (b x)) U
  exact ((actReal (E := E)).contDiff.comp_contDiffOn ha).clm_apply hb

end ANNS.ExteriorAction
