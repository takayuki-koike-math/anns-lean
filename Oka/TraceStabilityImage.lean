module

public import Oka.TraceStabilityKernel

/-! Classes extending sufficiently far come from uncut coefficients, even when the ideal is not point-supported. -/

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

omit [T2Space X] in
theorem range_le (M : SheafOfModules.{0} R) (r : n ≤ m) :
    LinearMap.range (send u q p d P M n) ≤ LinearMap.range (down u q p d M l r) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,send_down u q p d l r x⟩

include hf w e in
theorem image (r : n ≤ m) :
    LinearMap.range (down u q p d M l r) = LinearMap.range (send u q p d P M n) := by
  refine le_antisymm ?_ (range_le u q p d l M r)
  rintro _ ⟨x,rfl⟩
  obtain ⟨x,rfl⟩ := (TraceChart.atLevel u q c p d l w hf m).surjective x
  obtain ⟨y,hy⟩ := e.lift q ⟨x,rfl⟩
  obtain ⟨v,rfl⟩ := (LocalAdic.germOpen u M q c p W).surjective y
  exact ⟨SupportTrace.equiv u.σ c p M hf q v,
    (TraceChart.atLevel_send u q c p d l w hf n v).symm.trans
      ((congrArg (TraceChart.atLevel u q c p d l w hf n) hy).trans
        (TraceChart.atLevel_down u q c p d l w hf r x))⟩
end Oka.Grauert.TraceStability
