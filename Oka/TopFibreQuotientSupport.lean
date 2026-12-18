module

public import Oka.TopFibreClosedJump

/-! Exact support after cutting by a local ideal when the dimension bound holds along its zeros. All positive powers have the same support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TopFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank CohomologicalDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (ht : Adic.AtMost u q p (moduleSupport M))
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (hD : ∀ V, Function.Injective (D.map V))
variable (bound : ∀ y : Y, CohomologicalDimension.relative M y a hf ≤ q)

variable (e : ∀ y ∈ zeros P, relative M y a hf ≤ q)
include c a b hf hM l e

theorem support_eq :
    moduleSupport (Parameter.image u (TraceIdeal.cut u d P M) q) =
      moduleSupport (Parameter.image u M q) ∩ zeros P := by
  have r := TopTrace.canonical u q c d a b hf hM l
    (fun y hy => (relative_le u M q y a b hf).mp (e y hy))
  have hn := Godement.proper_subset hf (Parameter.epi_support M (TraceIdeal.out u d P M))
  exact r.support_eq D c b (grauert_on_support u a b hf hM q).1
    (grauert_on_support u a b hn ((l.pulled u).coherent T d hM) q).1

theorem support_powers {n : ℕ} (hn : 0 < n) :
    moduleSupport (Parameter.image u (TraceTower.piece u d P M n) q) =
      moduleSupport (Parameter.image u M q) ∩ zeros P := by
  have z := zeros_power D P hn
  exact (support_eq u q c d a b hf hM (l.pow D n) (fun y hy => e y (z.le hy))).trans
    (congrArg (fun W => moduleSupport (Parameter.image u M q) ∩ W) z)

omit l e in
theorem closed_support (hE : AnalyticSubset B E) (t : ∀ y ∈ E, relative M y a hf ≤ q) :
    moduleSupport (Parameter.image u (closedCoefficients u d E M) q) =
      moduleSupport (Parameter.image u M q) ∩ E := by
  have z := zeros_along D hE.closed
  exact (support_eq u q c d a b hf hM (IdealFamily.analytic D b hE)
    (fun y hy => t y (z.le hy))).trans
    (congrArg (fun W => moduleSupport (Parameter.image u M q) ∩ W) z)
end Oka.Grauert.TopFibre
