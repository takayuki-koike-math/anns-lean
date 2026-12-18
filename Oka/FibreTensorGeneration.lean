module

public import Oka.FibreTensorKernel

/-! Generation of cohomology by a family of arrows and the case of the zero module. -/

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

/-- All cohomology classes are finite sums of images from the original sheaf. -/
def Generated (q : ℕ) (u : E → (F ⟶ G)) : Prop :=
  ∀ U : AddSubgroup (G.H q), (∀ y z, Sheaf.H.map (u y) q z ∈ U) → ∀ z, z ∈ U

variable {D : Action R F q} {u : E → (F ⟶ G)}

theorem zero_cohomology [Subsingleton E] (t : Stalks D u) : Subsingleton (G.H q) := by
  have g : 𝟙 G = 0 := by
    apply AbPoint.ext
    intro x z
    rw [AbPoint.id,AbPoint.zero]
    obtain ⟨e,_⟩ := t x
    obtain ⟨w,rfl⟩ := e.surjective z
    have hz : w = 0 := by
      induction w using TensorProduct.inductionOn with
      | tmul y z => rw [Subsingleton.elim y 0,TensorProduct.zero_tmul]
      | add a b ha hb => rw [ha,hb,add_zero]
    rw [hz,map_zero]
  have := coh_additive Z q
  have e (z : G.H q) : z = 0 := by
    calc
      z = AbPoint.apply (cohomology Z q) (𝟙 G) z := (Sheaf.H.map_id_apply z).symm
      _ = 0 := by rw [g,apply_zero]
  exact ⟨fun y z => (e y).trans (e z).symm⟩

theorem gen_zero [Subsingleton E] (t : Stalks D u) : Generated q u := by
  have := zero_cohomology t
  intro U _ z
  rw [Subsingleton.elim z 0]
  exact U.zero_mem

omit [AddCommGroup E]

theorem Generated.onto {K : Type} [AddCommGroup K] (h : Generated q u) (a : K →+ G.H q)
    (i : ∀ y z, ∃ k, a k = Sheaf.H.map (u y) q z) : Function.Surjective a :=
  h a.range i

theorem Generated.vanish {K : Type} [AddCommGroup K] (h : Generated q u) (a : G.H q →+ K)
    (i : ∀ y z, a (Sheaf.H.map (u y) q z) = 0) (z : G.H q) : a z = 0 :=
  h a.ker i z
end Oka.Grauert.FibreTensor
