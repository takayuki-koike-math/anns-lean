module

public import ANNS.ChapterIII.SerreSeparation
public import ANNS.ChapterI.StrongDualSeparate

/-! # ANNS III.2.132. Strong convergence on bounded subsets of the cohomology itself -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000

namespace ANNS.ChapterIII.DolbeaultQuotient
open NonnegativeCohomology Topology Function Set

variable {F : ℕ → Type} [∀ n, AddCommGroup (F n)] [∀ n, Module ℂ (F n)]
    [∀ n, UniformSpace (F n)] [∀ n, IsUniformAddGroup (F n)]
    [∀ n, ContinuousSMul ℂ (F n)] [∀ n, T2Space (F n)]
    [∀ n, CompleteSpace (F n)] [∀ n, FirstCountableTopology (F n)]
    (D : ∀ n, F n →L[ℂ] F (n+1)) (h : ∀ n, (D (n+1)).comp (D n) = 0)
    (j : ℕ)

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]

def curryCL {W : Type} [AddCommGroup W] [Module ℂ W]
    (u : W →ₗ[ℂ] Module.Dual ℂ Z) (hc : ∀ w, Continuous (u w)) :
    W →ₗ[ℂ] StrongDual ℂ Z where
  toFun w := ⟨u w,hc w⟩
  map_add' x y := ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun (map_add u x y) z
  map_smul' c x := ContinuousLinearMap.ext fun z ↦ DFunLike.congr_fun (map_smul u c x) z

variable [ContinuousSMul ℂ Z]

theorem strong_quotient (T : Group D h j →ₗ[ℂ] StrongDual ℂ Z)
    (ht : ∀ z, Continuous fun x ↦ T x z) : Continuous T := by
  apply (quotient_map D h j).continuous_iff.mpr
  let : CompleteSpace (cycles (delta D) j) := (closed_cycles D j).completeSpace_coe
  let : IsUniformAddGroup (cycles (delta D) j) :=
    (cycles (delta D) j).toAddSubgroup.isUniformAddGroup
  let : FirstCountableTopology (cycles (delta D) j) :=
    Topology.IsInducing.firstCountableTopology (f := (cycles (delta D) j).subtype) .subtypeVal
  exact FullTestDuality.strong_of_separate (T.comp (quotient D h j).toLinearMap)
    (fun z ↦ (ht z).comp (quotient D h j).continuous)

end ANNS.ChapterIII.DolbeaultQuotient
