module

public import Oka.TraceFormalPoint
public import Oka.LocalEstimates

/-! Comparison of the kernel filtration with powers in the intrinsic stalk module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceStability
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower Stein.Open Locality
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
variable (e : Adic.Estimate (openLift u W.U) (localSource (f := f) M W.U)
  (subScalars W.U c) W.x (Adic.mixed W.list m) (Adic.mixed W.list n))

theorem multiples_iff (P : Ideals S) (n : ℕ) (x : Adic.E u q c p M) :
    let _ := StalkModule.structureAt c (Parameter.image u M q) p
    TraceFormal.linear u q c p hf x ∈ multiples u q p M P n ↔
      x ∈ LocalAdic.filtration u M q c p (P p) n :=
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  TraceChange.mem_transport (power D P n p) (TraceFormal.linear u q c p hf) x

include hf l w e in
theorem kernel :
    LinearMap.ker (send u q p d P M m) ≤ multiples u q p M P n := by
  let _ := StalkModule.structureAt c (Parameter.image u M q) p
  intro x hx
  obtain ⟨x,rfl⟩ := (TraceFormal.linear u q c p hf).surjective x
  apply (multiples_iff u q c p hf P n x).mpr
  apply (LocalAdic.mem_filtration u M q c p W x n).mpr
  apply e.kernel q
  apply (TraceChart.atLevel u q c p d l w hf m).injective
  exact (TraceChart.atLevel_send u q c p d l w hf m x).trans
    ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
end Oka.Grauert.TraceStability
