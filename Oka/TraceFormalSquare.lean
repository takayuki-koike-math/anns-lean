module

public import Oka.TraceFormalStalk

/-! On completed classes the intrinsic comparison agrees with the local comparison at every order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFormal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable {P Q : Ideals S} {I : Type} {U : Opens Y}
variable (d : ℂ →+* Coeff R ⊤) {v : M ⟶ N}
variable {K : Ideal (Coeff S ⊤)}
variable {Z : Ideals S} {F : SheafOfModules.{0} R} {i j n m : ℕ}
variable (l : Local P) {W : LocalAdic.Equations S p (P p)} (w : TraceChart.Fits W)
variable [T2Space X] (hf : ProperSupport f M)

theorem square (x : LocalAdic.completion u M q c p (P p)) :
    TraceTower.comparison u q p d M l (transport u q c p hf P x) =
      TraceChart.system u q c p d l w hf (LocalAdic.compare u M q c p W x) := by
  apply TraceTower.ext u q p d M l
  intro n
  obtain ⟨v,h⟩ := FormalComparison.represents D c p (P p)
    (K := Parameter.image u M q) (z := x) n
  rw [TraceChart.on_rep u q c p d l w hf h,evaluate,transport_jet u q c p hf h]
  rfl

include w hf in
theorem criterion :
    Function.Bijective (TraceTower.comparison u q p d M l) ↔
      Function.Bijective (LocalAdic.compare u M q c p W) := by
  have e : (TraceTower.comparison u q p d M l) ∘ (transport u q c p hf P) =
      (TraceChart.system u q c p d l w hf) ∘ (LocalAdic.compare u M q c p W) :=
    funext (square u q c p d l w hf)
  rw [← Function.Bijective.of_comp_iff (TraceTower.comparison u q p d M l)
    (transport u q c p hf P).bijective,e,
    Function.Bijective.of_comp_iff' (TraceChart.system u q c p d l w hf).bijective]
end Oka.Grauert.TraceFormal
