module

public import Oka.IdealFamilyCoherent

/-! A local generating family for the product of an ideal system and a finite type module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype J]
variable (P : Ideals S)

abbrev part (M : SheafOfModules.{0} S) (p : Y) : Part c M p :=
  let _ := structureAt c M p
  P p • (⊤ : Submodule (stalk S p) (ComplexStalk.G c M p))

variable {P}
include D in
theorem Defines.products {a : I → Coeff S U} (h : Defines P a)
    (s : J → Sec M U) (t : Generates M s) (hp : p ∈ U) :
    part c P M p = familyAt c (fun j : I × J => a j.1 • s j.2) hp := by
  let _ := StalkRing.ring D p
  let _ := structureAt c M p
  have q : Submodule.span (stalk S p) (range (germs c s hp)) = ⊤ :=
    germs_generate c t hp
  have e := span_products (fun i => StalkRing.germ S hp (a i)) (germs c s hp)
  rw [q] at e
  have v : (fun j : I × J => StalkRing.germ S hp (a j.1) • germs c s hp j.2) =
      germs c (fun j : I × J => a j.1 • s j.2) hp :=
    funext fun _ => act_germ c M hp _ _
  rw [v,← show P p = Ideal.span (range fun i => StalkRing.germ S hp (a i)) from h p hp] at e
  exact e

include D in
theorem Local.product (k : Local P) (hM : M.IsFiniteType) :
    FinitelyGenerated c (part c P M) := by
  intro p
  obtain ⟨U,hp,I,fI,a,h⟩ := k p
  obtain ⟨V,hv,J,fJ,s,t⟩ := generating hM p
  let i : U ⊓ V ≤ U := inf_le_left
  let j : U ⊓ V ≤ V := inf_le_right
  exact ⟨U ⊓ V,⟨hp,hv⟩,I × J,inferInstance,
    fun d => ρ S i (a d.1) • rst M j (s d.2),
    fun _ hy => (h.restrict i).products D c _ (t.cut j) hy⟩
end Oka.Grauert.IdealFamily
