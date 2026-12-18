module

public import Oka.JetInterpolationDiscrete

/-! Simultaneous interpolation for arbitrary families of linear maps that factor pointwise through finite jets. The factors are allowed to have different targets. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkRing StalkModule Stein.Thickening LocalRank
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {K L E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable (d : Remmert.Isolated E) (b : Atlas B) (hM : Coherent S M) (hN : Coherent S N)
variable (w : M ⟶ N)
variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] (H : IsStein B)
variable {V' : E → Type} [∀ p, AddCommGroup (V' p)] [∀ p, Module ℂ (V' p)]
variable (φ : ∀ y : E, G c M y.val →ₗ[ℂ] V' y)
variable (hφ : ∀ y : E, ∃ n, ∀ x, x ∈ power D c M y.val n → φ y x = 0)

def evaluation :
    let _ := Serre.sectionsModule c M
    Sec M ⊤ →ₗ[ℂ] ∀ y : E, (φ y).range :=
  let _ := Serre.sectionsModule c M
  LinearMap.pi (fun y => (φ y).rangeRestrict.comp (globalMap c y.val M))

include d D hM b H hφ

theorem realize_values (x : ∀ y : E, G c M y.val) :
    ∃ s : Sec M ⊤, ∀ y, φ y (atPoint c M y.val s) = φ y (x y) := by
  choose n hn using hφ
  obtain ⟨s,hs⟩ := jets D c b hM H d n x
  exact ⟨s,fun y => sub_eq_zero.mp ((map_sub _ _ _).symm.trans (hn y _ (hs y)))⟩

theorem onto :
    let _ := Serre.sectionsModule c M
    Function.Surjective (evaluation c φ) := by
  let _ := Serre.sectionsModule c M
  dsimp only
  intro v
  choose x hx using fun y => (v y).property
  obtain ⟨s,hs⟩ := realize_values D c d b hM H φ hφ x
  exact ⟨s,funext fun y => Subtype.ext ((hs y).trans (hx y))⟩
end Oka.Grauert.JetInterpolation
