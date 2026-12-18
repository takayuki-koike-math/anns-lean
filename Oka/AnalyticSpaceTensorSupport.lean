module

public import Oka.AnalyticSpaceTensorCoherent
public import Oka.AnalyticSpaceSupportPull

/-! The support of the tensor product of two coherent analytic sheaves is the intersection, including over nonreduced points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

open IsLocalRing TensorProduct

theorem detects (R E F : Type) [CommRing R] [IsLocalRing R]
    [AddCommGroup E] [Module R E] [Module.Finite R E]
    [AddCommGroup F] [Module R F] [Module.Finite R F] :
    Subsingleton (E ⊗[R] F) ↔ Subsingleton E ∨ Subsingleton F := by
  refine ⟨fun e => ?_,fun t => by rcases t with a | a <;> infer_instance⟩
  by_contra! h
  let K := ResidueField R
  have e₁ : Nontrivial (K ⊗[R] E) :=
    not_subsingleton_iff_nontrivial.mp fun a =>
      not_subsingleton_iff_nontrivial.mpr h.1
        ((IsLocalRing.subsingleton_tensorProduct (R := R)).mp a)
  have e₂ : Nontrivial (K ⊗[R] F) :=
    not_subsingleton_iff_nontrivial.mp fun a =>
      not_subsingleton_iff_nontrivial.mpr h.2
        ((IsLocalRing.subsingleton_tensorProduct (R := R)).mp a)
  have e₃ : Nontrivial (K ⊗[R] (E ⊗[R] F)) :=
    (AlgebraTensorModule.distribBaseChange R K E F).toEquiv.nontrivial_congr.mpr inferInstance
  exact not_subsingleton_iff_nontrivial.mpr e₃ inferInstance

theorem support (m : Coherent X.R M) (n : Coherent X.R N) :
    moduleSupport (obj M N) = moduleSupport M ∩ moduleSupport N := by
  ext x
  apply not_iff_not.mp
  rw [Set.mem_inter_iff,not_and_or,not_support _ (coherent m n).1,not_support _ m.1,
    not_support _ n.1]
  let _ := ring X.T x
  let _ := structureAt X.scalars M x
  let _ := structureAt X.scalars N x
  let _ := StalkModule.finite X.scalars M x m.1
  let _ := StalkModule.finite X.scalars N x n.1
  exact (stalkEquiv M N x).toEquiv.subsingleton_congr.symm.trans
    (detects (X.LocalRing x) (G X.scalars M x) (G X.scalars N x))
end Tensor
end Oka.Grauert.AnalyticSpace
