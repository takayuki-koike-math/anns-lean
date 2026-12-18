module

public import Oka.FormalComparisonExact

/-! Exactness survives completion at any middle term of a complex of finite modules. There is no surjectivity hypothesis on the second map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule
section
variable {R : Type} [CommRing R] (I : Ideal R)
variable {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
variable [Module R V] [Module R W] [Module R Z]
variable (f : V →ₗ[R] W) (g : W →ₗ[R] Z)

theorem middle [IsNoetherianRing R] [Module.Finite R W] [Module.Finite R Z]
    (h : Function.Exact f g) :
    Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) := by
  have e : Function.Exact f g.rangeRestrict := by
    intro x
    rw [← h x]
    exact ⟨fun k => congrArg Subtype.val k,fun k => Subtype.ext k⟩
  have he := exact_map I f g.rangeRestrict e (by rintro ⟨y,x,hx⟩; exact ⟨x,Subtype.ext hx⟩)
  have hi := AdicCompletion.map_injective I g.range.subtype_injective
  have eq : g.range.subtype.comp g.rangeRestrict = g := by ext; rfl
  intro x
  apply Iff.trans _ (he x)
  rw [← hi.eq_iff,map_zero,AdicCompletion.map_comp_apply,eq]
end

variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (p : Y) (I : Ideal (stalk S p))
variable {K L J : SheafOfModules.{0} S} (e : K ⟶ L) (d : L ⟶ J)
variable (b : Atlas B)
include b

theorem completed_exact {C : ShortComplex (SheafOfModules.{0} S)}
    (h : C.Exact) (hf : C.X₂.IsFiniteType) (ht : C.X₃.IsFiniteType) :
    Function.Exact (completed D c p I C.f) (completed D c p I C.g) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c C.X₁ p
  let _ := structureAt c C.X₂ p
  let _ := structureAt c C.X₃ p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c C.X₂ p hf
  have := StalkModule.finite c C.X₃ p ht
  exact middle I (linear c p C.f) (linear c p C.g) (ComplexStalk.exact c p h)

theorem kernel_exact (hK : K.IsFiniteType) (hL : L.IsFiniteType) :
    Function.Exact (completed D c p I (kernel.ι e)) (completed D c p I e) := by
  let _ := StalkRing.ring D p
  let _ := structureAt c (kernel e) p
  let _ := structureAt c K p
  let _ := structureAt c L p
  have := StalkRing.noetherian D b p
  have := StalkModule.finite c K p hK
  have := StalkModule.finite c L p hL
  exact middle I (linear c p (kernel.ι e)) (linear c p e)
    (ComplexStalk.exact c p (ShortComplex.exact_kernel e))
end Oka.Grauert.FormalComparison
