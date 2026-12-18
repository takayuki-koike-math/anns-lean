module

public import Oka.FlatnessOpenIdeal
public import Oka.FormalComparisonRees

/-! The comparison with an enlarged ideal factors through the image modulo the error ideal. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Flatness
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open IsLocalRing RingTheory.Sequence
variable {R : Type} [CommRing R] {M N F K : Type}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup F] [Module R F] [AddCommGroup K] [Module R K]

open scoped TensorProduct


theorem approximation (I B : Ideal R) {x : M ⊗[R] I}
    (z : I.subtype.lTensor M x = 0)
    (h : Function.Injective ((I ⊔ B : Ideal R).subtype.lTensor M)) :
    ∃ y : M ⊗[R] (B.mkQ.comp I.subtype).ker,
      (B.mkQ.comp I.subtype).ker.subtype.lTensor M y = x := by
  let J := I ⊔ B
  let i := Submodule.inclusion (show I ≤ J from le_sup_left)
  let f := B.mkQ.comp I.subtype
  have t : i.lTensor M x = 0 := by
    apply h
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    exact z
  have m : ∀ y : J, B.mkQ (y : R) ∈ f.range := by
    intro y
    obtain ⟨u,hu,b,hb,e⟩ := Submodule.mem_sup.mp y.property
    refine ⟨⟨u,hu⟩,?_⟩
    change B.mkQ u = B.mkQ (y : R)
    rw [← e,map_add, show B.mkQ b = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hb,add_zero]
  let g := (B.mkQ.comp J.subtype).codRestrict f.range m
  have hf : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,⟨v,rfl⟩⟩
    exact ⟨v,rfl⟩
  have eq : Function.Exact f.ker.subtype f.rangeRestrict := by
    intro v
    rw [← Submodule.coe_eq_zero]
    exact LinearMap.exact_subtype_ker_map f v
  apply (lTensor_exact M eq hf x).mp
  rw [show f.rangeRestrict = g.comp i from rfl, LinearMap.lTensor_comp,
    LinearMap.comp_apply,t,map_zero]
end Oka.Grauert.Flatness
