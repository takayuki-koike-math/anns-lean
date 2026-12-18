module

public import Oka.FibreTensorGenerate

/-! Surjectivity of the tensor comparison for arbitrary finite-length coefficients. -/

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
variable [IsLocalRing R] {D : Action R F q} {a : F ⟶ L} {u : E → (F ⟶ G)}

theorem surjective (f : Flat D) (r : Reduction D (maximalIdeal R) a)
    (s : Function.Surjective (Sheaf.H.map a q)) (h : IsFiniteLength R E)
    (t : Stalks D u) (b : E ⊗[R] D.coh.A →+ G.H q)
    (e : ∀ y z, b (y ⊗ₜ[R] z) = Sheaf.H.map (u y) q (D.coh.e z)) :
    Function.Surjective b := by
  apply (generate f r s h t).onto
  intro y z
  obtain ⟨z,rfl⟩ := D.coh.e.surjective z
  exact ⟨_,e y z⟩
end Oka.Grauert.FibreTensor
