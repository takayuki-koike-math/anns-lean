module

public import ANNS.ChapterIII.BundleTransport
public import ANNS.ChapterIII.DualSheaf
public import ANNS.ChapterIII.HomBundleNaturality
public import Mathlib.LinearAlgebra.Contraction

/-! # ANNS III.2.12–14. The tensor product on the actual algebraic tensor of each pair of fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace Tensor

open scoped TensorProduct

def contract (x : X) :
    (V x ⊗[ℂ] W x) ≃ₗ[ℂ] (Module.Dual ℂ (V x) →ₗ[ℂ] W x) := by
  letI := P.finiteDimensional x
  exact (TensorProduct.congr (Module.evalEquiv ℂ (V x)) (LinearEquiv.refl ℂ (W x))).trans
    (dualTensorHomEquiv ℂ (Module.Dual ℂ (V x)) (W x))

theorem pure (v : V x) (w : W x) (a : Module.Dual ℂ (V x)) :
    contract (W := W) P x (v ⊗ₜ[ℂ] w) a = a v • w := by
  let := P.finiteDimensional x
  rw [contract,LinearEquiv.trans_apply,TensorProduct.congr_tmul,dualTensorHomEquiv_tmul,
    Module.evalEquiv_apply]
  rfl

abbrev operators : Object A (r*s) := HomBundle.bundle (Dual.bundle P).data Q

def coordinates : Coordinates A (fun x ↦ V x ⊗[ℂ] W x) (r*s) :=
  (operators P Q).data.transport (contract (W := W) P)

abbrev bundle : Object A (r*s) := (coordinates P Q).object

def asOperators : (bundle P Q).data.Iso (operators P Q).data :=
  (operators P Q).data.transportIso (contract (W := W) P)

theorem good_iff (f : ∀ x, V x ⊗[ℂ] W x) :
    (bundle P Q).data.Good f x ↔
      (operators P Q).data.Good (fun z ↦ contract (W := W) P z (f z)) x :=
  (operators P Q).data.transport_good (contract (W := W) P)

end Tensor

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
