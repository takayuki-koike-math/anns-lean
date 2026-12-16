module

public import Oka.BoundedTorsionLayers
public import Oka.StalkParameter
public import Oka.ParameterPower

/-! A single exponent annihilates all parameter-power torsion in a finite type stalk, including nonreduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ComplexStalk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I : Type}
variable (c : ℂ →+* Coeff S ⊤) {M N F : SheafOfModules.{0} S}


open Parameter PowerBound

theorem comp (a : M ⟶ N) (b : N ⟶ F) (x : G c M p) :
    morph c p (a ≫ b) x = morph c p b (morph c p a x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,morph_germ,morph_germ]
  rfl

theorem id (x : G c M p) : morph c p (𝟙 M) x = x := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ]
  rfl

variable {B : Functions Y} (D : Thickening S B)

theorem scale_mul (x : G c M p) (z w : Coeff S ⊤) :
    scale D c M p (z*w) x = scale D c M p w (scale D c M p z x) := by
  unfold scale
  rw [times_mul,comp]

theorem stable (b : Atlas B) (p : Y) (z : Coeff S ⊤) (h : M.IsFiniteType) :
    ∃ n, ∀ (m : ℕ) (x : G c M p), scale D c M p (z^m) x = 0 →
      scale D c M p (z^n) x = 0 := by
  obtain ⟨n,hn⟩ := bounded D b p z h
  refine ⟨n,fun m x hx => ?_⟩
  obtain ⟨U,_,hu,y,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [scale_germ] at hx
  obtain ⟨V,hv,i,he⟩ := vanishes hx
  change rst M i (powAct (M := M) z m y) = 0 at he
  rw [PowerBound.restrict] at he
  obtain ⟨W,j,hw,hw'⟩ := hn hv _ m he
  rw [← at_res c i hv,← at_res c j hw,scale_germ]
  exact (congrArg (germ c M hw) hw').trans (at_zero c _)

end Oka.Grauert.ComplexStalk
