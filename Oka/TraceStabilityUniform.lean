module

public import Oka.TraceStabilityImage

/-! Uniform in every cohomological degree: cofinality of the kernels and stabilization of the transition images. -/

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
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)

include c a b hf hM

theorem estimates (n : ℕ) :
    ∃ j : ℕ, ∃ h : n ≤ j, ∀ m, ∀ r : j ≤ m, ∀ q : ℕ,
      LinearMap.ker (send u q p d P M m) ≤ multiples u q p M P n ∧
      LinearMap.range (down u q p d M l (h.trans r)) = LinearMap.range (send u q p d P M n) := by
  obtain ⟨W,w⟩ := TraceChart.exists_chart l p
  let _ := W.U.isOpen.locallyCompactSpace
  let _ := (Transfer.pre f W.U).isOpen.locallyCompactSpace
  obtain ⟨j,h,e⟩ := Adic.estimate (openLift u W.U) (localSource (f := f) M W.U)
    (subScalars W.U c) W.x (sub_atlas a (Transfer.pre f W.U)) (sub_atlas b W.U)
    (hf.restrict W.U) (Open.coherent _ hM) W.list n
  refine ⟨j,h,fun m r q => ?_⟩
  have t := e.deeper (Adic.mixed_le W.list r)
  exact ⟨kernel u q c p d l w hf t,image u q c p d l w hf t (h.trans r)⟩

theorem stable (n : ℕ) :
    ∃ j : ℕ, ∃ h : n ≤ j, ∀ m, ∀ r : j ≤ m, ∀ q : ℕ,
      LinearMap.range (down u q p d M l (h.trans r)) =
        LinearMap.range (ev u q p d M l n) := by
  obtain ⟨j,h,t⟩ := estimates u c p d a b hf hM l n
  exact ⟨j,h,fun m r q => (t m r q).2.trans (TraceFormal.range_ev u q c p d a b hf hM l n).symm⟩
end Oka.Grauert.TraceStability
