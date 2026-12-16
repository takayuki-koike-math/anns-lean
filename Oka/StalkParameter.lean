module

public import Oka.ComplexStalkQuotient
public import Oka.ParameterSupport

/-! Reduction and torsion on linear stalks, computed by the action of the parameter on germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}


open Parameter
namespace ComplexStalk

abbrev scale (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (L : SheafOfModules.{0} S)
    (p : Y) (z : Coeff S ⊤) := morph c p (times D L z)

theorem scale_germ (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
    (h : p ∈ U) (x : Sec L U) (z : Coeff S ⊤) :
    scale D c L p z (germ c L h x) = germ c L h (ρ S (le_top (a := U)) z • x) :=
  morph_germ c (times D L z) h x

abbrev Reduction (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (L : SheafOfModules.{0} S)
    (p : Y) (z : Coeff S ⊤) := G c L p ⧸ (scale D c L p z).range

abbrev Killed (D : Thickening S B) (c : ℂ →+* Coeff S ⊤) (L : SheafOfModules.{0} S)
    (p : Y) (z : Coeff S ⊤) := ↥(scale D c L p z).ker

end ComplexStalk

theorem ShortLinear.ends {H E F G K : Type} [AddCommGroup H] [AddCommGroup E]
    [AddCommGroup F] [AddCommGroup G] [AddCommGroup K] [Module ℂ H] [Module ℂ E]
    [Module ℂ F] [Module ℂ G] [Module ℂ K] {a : E →ₗ[ℂ] F} {b : F →ₗ[ℂ] G}
    (h : ShortLinear a b) (l : H ≃ₗ[ℂ] E) (r : G ≃ₗ[ℂ] K) :
    ShortLinear (a.comp l.toLinearMap) (r.toLinearMap.comp b) := by
  refine ⟨h.inj.comp l.injective,?_,r.surjective.comp h.onto⟩
  intro y
  change r (b y) = 0 ↔ ∃ x, a (l x) = y
  rw [r.map_eq_zero_iff,h.exact]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨l.symm z,by rw [LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,rfl⟩

end Oka.Grauert
