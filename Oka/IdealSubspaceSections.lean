module

public import Oka.IdealSubspaceSheaf

/-! The equivalence of sections induced by an isomorphism of module sheaves. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

def onSections (i : M ≅ N) : Sec M ⊤ ≃ₗ[Coeff S ⊤] Sec N ⊤ :=
  { action i.hom ⊤ with
    invFun := action i.inv ⊤
    left_inv := by
      intro x
      change action i.inv ⊤ (action i.hom ⊤ x) = x
      rw [action_comp,i.hom_inv_id]
      rfl
    right_inv := by
      intro x
      change action i.hom ⊤ (action i.inv ⊤ x) = x
      rw [action_comp,i.inv_hom_id]
      rfl }
end Oka.Grauert.IdealFamily

