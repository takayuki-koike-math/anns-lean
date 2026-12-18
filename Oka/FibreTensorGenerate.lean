module

public import Oka.FibreTensorLayer

/-! Generation of cohomology for all modules of finite length by dévissage. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FibreTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Cartan AbPoint
variable {Z : Type} [TopologicalSpace Z] {F G L : AbSheaf Z}
variable {R : Type} [CommRing R] {E E' : Type}
variable [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
variable {q : ℕ} {P : AbSheaf Z ⥤ AddCommGrpCat.{0}}
open scoped TensorProduct

open IsLocalRing
variable [IsLocalRing R] {D : Action R F q} {a : F ⟶ L}

/-- Surjectivity for the residue field propagates to arbitrary finite length coefficients. -/
theorem generate (f : Flat D) (r : Reduction D (maximalIdeal R) a)
    (s : Function.Surjective (Sheaf.H.map a q)) (h : IsFiniteLength R E)
    {u : E → (F ⟶ G)} (t : Stalks D u) : Generated q u := by
  let P := fun (Y : Type) [AddCommGroup Y] [Module R Y] =>
    ∀ {W : AbSheaf Z} {v : Y → (F ⟶ W)}, Stalks D v → Generated q v
  suffices ∀ (Y : Type) [AddCommGroup Y] [Module R Y], IsFiniteLength R Y → P Y from
    this E h t
  intro Y _ _ hy
  refine FiniteLayer.induction P ?_ ?_ hy
  · intro A _ _ _ B v hv
    exact gen_zero hv
  · intro A _ _ K w ih B v hv
    obtain ⟨j,hj,hmono⟩ := simple_subsheaf K w hv r f
    have := r.epi
    obtain ⟨z,hz,e⟩ := quotient_stalks K w hv j hj
    exact add_layer j _ hj s (ih hz) e
end Oka.Grauert.FibreTensor
