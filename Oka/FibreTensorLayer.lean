module

public import Oka.FibreTensorGeneration

/-! Lifting cohomology classes through one short exact sequence. -/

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

variable {D : Action R F q} {u : E → (F ⟶ G)} {I : Ideal R} {a : F ⟶ L}

omit [AddCommGroup E] [AddCommGroup E'] in
/-- Lift generators from a quotient and then lift the difference through the subsheaf. -/
theorem add_layer (j : L ⟶ G) [Mono j] (y : E) (k : a ≫ j = u y)
    (s : Function.Surjective (Sheaf.H.map a q))
    {v : E' → (F ⟶ cokernel j)}
    (h : Generated q v) (e : ∀ z, ∃ t, v z = u t ≫ cokernel.π j) : Generated q u := by
  intro U l x
  let p := Sheaf.H.map (cokernel.π j) q
  have hp : ∀ z w, Sheaf.H.map (v z) q w ∈ U.map p := by
    intro z w
    obtain ⟨t,ht⟩ := e z
    rw [ht,Sheaf.H.map_comp_apply]
    exact ⟨_,l t w,rfl⟩
  obtain ⟨z,hz,hzx⟩ := h (U.map p) hp (p x)
  have eq : p (x - z) = 0 := by rw [map_sub,hzx,sub_self]
  obtain ⟨b,hb⟩ := cokernel_lift j q _ eq
  obtain ⟨w,rfl⟩ := s b
  rw [← Sheaf.H.map_comp_apply,k] at hb
  have b : x-z ∈ U := hb ▸ l y w
  simpa only [sub_add_cancel] using U.add_mem b hz
end Oka.Grauert.FibreTensor
