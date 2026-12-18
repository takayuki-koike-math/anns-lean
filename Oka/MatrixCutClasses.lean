module

public import Oka.MatrixCutAction
public import Oka.FiniteCoverImage

/-! The comparison to a stalk of cohomology respects the full local ring action, including nilpotents. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {U V W T O : Opens Y} {p : Y} {I J K : Type} {n : ℕ}
variable {A M N : SheafOfModules.{0} S} {b : A ⟶ M} {d : M ⟶ N}
variable {L : SheafOfModules.{0} S}

theorem classes_act (H : Model b d L O) (hp : p ∈ O) (z : stalk S p)
    (x y : CZ c d p) (e : StalkModule.act z x.val = y.val) :
    classes c H hp y = StalkModule.act z (classes c H hp x) := by
  obtain ⟨V,i,hv,a,rfl⟩ := StalkRing.repr z hp
  obtain ⟨W,j,hw,s,hs,he⟩ := rep_ker c d x hv
  have hh : action d W (ρ S j a • s) = 0 := by rw [map_smul,hs,smul_zero]
  have ey : ComplexStalk.germ c M hw (ρ S j a • s) = y.val := by
    rw [← act_germ,StalkRing.restrict,he,e]
  change assign c H hp y = StalkModule.act _ (assign c H hp x)
  rw [assign_eq c H hp (j.trans i) hw _ hh ey,
    assign_eq c H hp (j.trans i) hw _ hs he,cl_mul H _ _ _ hs,
    ← act_germ,StalkRing.restrict]

theorem stalk_classes_act {C : Tower S} (H : Model (C.d n) (C.d (n+1)) L O)
    (hp : p ∈ O) (z : stalk S p) :
    let _ := StalkRing.ring D p
    ∀ x, (stalk_classes D c (C := C) H hp).cl (z • x) =
      StalkModule.act z ((stalk_classes D c (C := C) H hp).cl x) := by
  let _ := StalkRing.ring D p
  dsimp only
  intro x
  exact classes_act c H hp z x (z • x) rfl
end Oka.Grauert.Perfect
