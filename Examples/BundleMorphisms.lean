import ANNS.ChapterIII.BundleMorphisms

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ANNS.ChapterII.Ringed HolBundle Coherence

section
open RankJump

attribute [local instance] PointFiber.fiberModule

example : L.Restricted E a ∧ E.Restricted L b ∧
    L.IsMap L (fun z ↦ (b z).comp (a z)) ∧
    ¬ L.Restricted L (fun z ↦ (b z).comp (a z)) :=
  remark_2_13

example : IsZero (kernel φ) := kernel_zero

example : Modules.Rank (Abelian.image φ) 1 := image_rank

example : PointFiber.fiberMap (S := Atlas.line.object) (0 : ℂ) (Abelian.image.ι φ) = 0 :=
  inclusion_zero

example : Coherent C ∧ C.IsFiniteType ∧ ¬ Modules.LocallyFree C := counterexample

example (z : ℂ) : Module.finrank ℂ (PointFiber.fiber Atlas.line.object z C) =
    if z = 0 then 1 else 0 := fiber_dimension z

end

open HolBundle.Presentation.HomBundle

variable {r s : ℕ} (P : Object A r) (Q : Object A s)

example (U : Opens X) : (P.sheaf.over U ⟶ Q.sheaf.over U) ≃
    {b : ∀ y : U, P.V y.val →ₗ[ℂ] Q.V y.val // (bundle P.data Q.data).data.IsSection U b} :=
  holomorphic P.data Q.data U

example : P.data.Trivial ↔ Nonempty (P.data.Frame ⊤) :=
  P.data.trivial_iff_frame

example : (ProductBundle.bundle A 0).sheaf ≅ SheafOfModules.free (Fin 0) :=
  example_2_14_trivial A 0

example (f : P.sheaf ⟶ Q.sheaf) :
    Coherent (kernel f) ∧ Coherent (Abelian.image f) ∧ Coherent (cokernel f) :=
  P.maps Q f
