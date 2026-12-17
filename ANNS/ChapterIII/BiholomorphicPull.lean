module

public import ANNS.ChapterIII.Biholomorphic
public import ANNS.ChapterIII.MontelSequence
public import Mathlib.Topology.Algebra.Algebra.Equiv

/-! # ANNS III.1, p.373. Pullback as an isomorphism of Fréchet algebras -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Biholomorphic

open Set Filter ComplexTangent Jacobian
open scoped Topology Classical ContDiff Matrix

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  {U : Set E} {V : Set F} {W : Set G} {f : E → F} {g : F → E} {p : E}

open TopologicalSpace Holomorphic
attribute [local instance] Holomorphic.loc

variable {m n : ℕ} {A : Opens (H n)} {B : Opens (H m)}
    {P : H n → H m} {Q : H m → H n}

def pull (h : Biholomorphic P Q A B) (f : AlgebraOn B) : AlgebraOn A :=
  ⟨⟨fun z ↦ f.val ⟨P z,h.map z.property⟩,
     f.val.continuous.comp ((h.forward.continuousOn.comp_continuous continuous_subtypeVal
      (fun z : A ↦ z.property)).subtype_mk _)⟩,fill B f.val ∘ P,
    h.analytic_comp_iff.mpr (analytic_fill f),fun z ↦ fill_apply f.val ⟨P z,h.map z.property⟩⟩

theorem pull_apply (h : Biholomorphic P Q A B) (f : AlgebraOn B) (x : A) :
    (h.pull f).val x = f.val ⟨P x,h.map x.property⟩ := rfl

theorem pull_continuous (h : Biholomorphic P Q A B) : Continuous h.pull := by
  let r : C(A,B) := ⟨fun z ↦ ⟨P z,h.map z.property⟩,
    (h.forward.continuousOn.comp_continuous continuous_subtypeVal
      (fun z : A ↦ z.property)).subtype_mk _⟩
  have hc := (ContinuousMap.compCLM ℂ ℂ r).continuous.comp
    (continuous_subtypeVal : Continuous (fun f : AlgebraOn B ↦ f.val))
  exact hc.subtype_mk fun f ↦ (h.pull f).property

theorem pull_symm (h : Biholomorphic P Q A B) (f : AlgebraOn B) :
    h.symm.pull (h.pull f) = f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro y
  rw [pull_apply,pull_apply]
  exact congrArg f.val (Subtype.ext (h.right y.property))

def pullEquiv (h : Biholomorphic P Q A B) : AlgebraOn B ≃A[ℂ] AlgebraOn A where
  toFun := h.pull
  invFun := h.symm.pull
  left_inv := h.pull_symm
  right_inv := h.symm.pull_symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  continuous_toFun := h.pull_continuous
  continuous_invFun := h.symm.pull_continuous

theorem pullEquiv_value (h : Biholomorphic P Q A B) (f : AlgebraOn B) (x : A) :
    (h.pullEquiv f).val x = f.val ⟨P x,h.map x.property⟩ := rfl

end ANNS.ChapterIII.Biholomorphic
