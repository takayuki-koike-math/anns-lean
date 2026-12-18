module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Tensor

/-! Flatness of the middle term of a tower detected on a faithfully flat extension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Classical
namespace Oka.Grauert.FaithfulDescent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000


open TensorProduct AlgebraTensorModule

theorem descend (R S M : Type) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Flat R M] [Module.FaithfullyFlat S M] : Module.Flat R S := by
  rw [Module.Flat.iff_lTensor_injective]
  intro I _
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := M)
    I.subtype Subtype.val_injective
  rw [← coe_lTensor (A := S),← EquivLike.injective_comp (cancelBaseChange R S S _ _),
    ← LinearEquiv.coe_coe,← LinearMap.coe_comp,lTensor_comp_cancelBaseChange,
    LinearMap.coe_comp,LinearEquiv.coe_coe,EquivLike.comp_injective] at h
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective S M
    (lTensor S S I.subtype)).mp h

theorem of_composite {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (h : g.FaithfullyFlat) (l : (g.comp f).Flat) :
    f.Flat := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.FaithfullyFlat S T := h
  have : Module.Flat R T := l
  exact descend R S T

theorem comp_iff {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (h : g.FaithfullyFlat) :
    (g.comp f).Flat ↔ f.Flat :=
  ⟨of_composite h,fun l => l.comp h.flat⟩
end Oka.Grauert.FaithfulDescent
