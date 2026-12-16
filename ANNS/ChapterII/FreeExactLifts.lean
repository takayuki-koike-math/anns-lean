module

public import ANNS.ChapterII.FreeExactSpan
public import ANNS.ChapterII.InternalHomLifts

/-! # ANNS II.3.103, II.3.108. Germs of the combined family over the common neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FreeGerms.Sequence

open Modules Descent Descent.Frame Twist Twist.LocalCoordinates SheafOfModules
open TensorStalk
open scoped Classical
universe u
variable {X : RingedSpace.{u}} {U V T D : Opens X} {M N : Modules.Mod X} {x : X} {I : Type u}

open Family
variable {C : ShortComplex (Modules.Mod X)} {K : Type u}
variable (v : I → sec C.X₁ U) (w : K → sec C.X₃ V)
    (k : D ≤ V) (b : K → sec C.X₂ D) (hb : ∀ i, C.g.val.app (op D) (b i) = resM k (w i))

def combined {M N : Modules.Mod X} (f : M ⟶ N) (v : I → sec M U) (b : K → sec N D) :
    I ⊕ K → sec N (U ⊓ D) :=
  Sum.elim (fun i ↦ resM inf_le_left (f.val.app (op U) (v i))) (fun j ↦ resM inf_le_right (b j))

theorem germ_combined (hx : x ∈ U ⊓ D) :
    (fun i ↦ germ C.X₂ hx (combined C.f v b i)) =
      Sum.elim (pointMap x C.f ∘ fun i ↦ germ C.X₁ hx.1 (v i))
        (fun j ↦ germ C.X₂ hx.2 (b j)) := by
  funext i
  cases i with
  | inl i => exact (germ_res inf_le_left _ hx).trans (pointMap_germ C.f hx.1 _).symm
  | inr j => exact germ_res inf_le_right _ hx

include hb in
theorem germ_lift (hx : x ∈ D) :
    (pointMap x C.g ∘ fun j ↦ germ C.X₂ hx (b j)) =
      (fun j ↦ germ C.X₃ (k hx) (w j)) := by
  funext j
  rw [Function.comp_apply,pointMap_germ,hb,germ_res]

include hb in
theorem generates (h : C.Exact) (hv : Generates v) (hw : Generates w) :
    Generates (combined C.f v b) := by
  intro y hy
  rw [germ_combined]
  apply Algebra.span _ (pointMap y C.g) _ _ ((TensorStalk.exact_iff _).mp h y) (hv y hy.1)
  rw [germ_lift w k b hb]
  exact hw y (k hy.2)

end ANNS.ChapterII.Ringed.FreeGerms.Sequence
