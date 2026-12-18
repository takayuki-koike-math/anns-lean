module

public import Oka.FlatRowStalk

/-! Control of support of finite powers, including zero copies. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Stein.Thickening SiteSections ComplexStalk StalkRing StalkModule Cartan Cech Parameter Adic RegularSequence
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {I : Type} {Ω : I → Opens X} {l : List I} {O V W : Opens Y} {p : Y} {n q : ℕ}
variable (c : ℂ →+* Coeff S ⊤)
variable (d : ℂ →+* Coeff R ⊤) {L : SheafOfModules.{0} R} {x : X} {m : ℕ}

theorem off_of_subsingleton (h : M.IsFiniteType) (t : Subsingleton (G d M x)) :
    x ∉ moduleSupport M := by
  refine Relative.off_of_germs h ?_
  intro U hx s
  have hs : ComplexStalk.germ d M hx s = 0 := t.elim _ _
  obtain ⟨V,hv,i,hi⟩ := ComplexStalk.vanishes hs
  exact ⟨V,hv,i,hi⟩

include d in
theorem copies_support (hM : Coherent R M) (n : ℕ) :
    moduleSupport (copies M n) ⊆ moduleSupport M := by
  intro x hx
  by_contra h
  refine off_of_subsingleton d (copies_coherent hM n).1 ?_ hx
  have ht := Principal.off_stalk d x h
  exact ⟨fun _ _ => (fibreValues d x).ext fun _ => ht.elim _ _⟩
end Oka.Grauert.Perfect
