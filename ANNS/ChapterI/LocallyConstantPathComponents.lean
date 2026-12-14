module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Analysis.Complex.Basic

/-! # Locally constant functions and path components

For locally path-connected spaces, the path-component quotient is discrete.
Every function on it pulls back to a locally constant function, and every
locally constant function descends because it is constant along each path.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function

namespace ANNS.AlgebraicTopology

variable (X : Type*) [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (F : Type*) [AddCommGroup F] [Module ℂ F]

omit [LocallyPathConnectedSpace X] [AddCommGroup F] [Module ℂ F] in
theorem locallyConstant_path {x y : X} (f : LocallyConstant X F) (p : Path x y) : f x=f y := by
  have h := (f.isLocallyConstant.comp_continuous p.continuous).apply_eq_of_preconnectedSpace
    (0 : unitInterval) 1
  change f.toFun x=f.toFun y
  simpa only [Function.comp_apply,p.source,p.target] using h

def pathComponentsLocallyConstantEquiv : (ZerothHomotopy X → F) ≃ₗ[ℂ] LocallyConstant X F where
  toFun f := ⟨f ∘ ZerothHomotopy.mk,(IsLocallyConstant.of_discrete f).comp_continuous
    ZerothHomotopy.isQuotientMap_mk.continuous⟩
  invFun f := ZerothHomotopy.lift f (fun _ _ p ↦ locallyConstant_path X F f p)
  left_inv f := by
    funext x
    induction x using ZerothHomotopy.rec
    rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pathComponentsLocallyConstantEquiv_apply (f : ZerothHomotopy X → F) (x : X) :
    pathComponentsLocallyConstantEquiv X F f x=f (ZerothHomotopy.mk x) := rfl

end ANNS.AlgebraicTopology
