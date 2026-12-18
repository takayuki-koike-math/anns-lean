module

public import Oka.AnalyticSpacePointModules
public import Oka.AnalyticSpaceTensorStalk

/-! On the reduced analytic point the stalk of a tensor product is the tensor product of the two complex stalks. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace PointModule
variable {M N P : SheafOfModules.{0} pt.R}

open TensorProduct

section
variable {R E F V : Type} [CommRing R] [AddCommGroup E] [AddCommGroup F] [AddCommGroup V]
variable [Module ℂ E] [Module ℂ F] [Module ℂ V] [Module R E] [Module R F] [Module R V]

def overField (u : ℂ →+* R) (s : Function.Surjective u)
    (a : ∀ z (x : E), u z • x = z • x) (b : ∀ z (x : F), u z • x = z • x)
    (c : ∀ z (x : V), u z • x = z • x) (e : E ⊗[R] F ≃ₗ[R] V) :
    E ⊗[ℂ] F ≃ₗ[ℂ] V := by
  let _ : SMulCommClass ℂ R E := ⟨fun z r x => by rw [← a,← a,smul_comm]⟩
  let _ : SMulCommClass R ℂ E := SMulCommClass.symm _ _ _
  let _ : CompatibleSMul R ℂ E F :=
    ⟨fun z x y => by rw [← a,← b,TensorProduct.smul_tmul]⟩
  let _ : CompatibleSMul ℂ R E F := ⟨fun r x y => by
    obtain ⟨z,rfl⟩ := s r
    rw [a,b,TensorProduct.smul_tmul]⟩
  let d := (equivOfCompatibleSMul R ℂ R E F).trans e
  refine { d.toEquiv with map_add' := map_add d, map_smul' := ?_ }
  intro z x
  change d (z • x) = z • d x
  rw [← c,← map_smul]
  congr 1
  induction x with
  | tmul x y => rw [TensorProduct.smul_tmul',TensorProduct.smul_tmul',a]
  | add x y hx hy => rw [smul_add,smul_add,hx,hy]
end

def tensor (M N : SheafOfModules.{0} pt.R) (p : pt) :
    G pt.scalars M p ⊗[ℂ] G pt.scalars N p ≃ₗ[ℂ] G pt.scalars (Tensor.obj M N) p := by
  let _ := ring pt.T p
  let _ := structureAt pt.scalars M p
  let _ := structureAt pt.scalars N p
  let _ := structureAt pt.scalars (Tensor.obj M N) p
  exact overField (pt.scalarAt p) (pt_scalar p)
    (constant_action pt.scalars M p) (constant_action pt.scalars N p)
    (constant_action pt.scalars (Tensor.obj M N) p) (Tensor.stalkEquiv M N p)
end PointModule
end Oka.Grauert.AnalyticSpace
