module

public import Oka.FormalDetectionGerms

/-! Spanning, independence and frames are detected by any choice of proper local ideals, varying point by point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalDetection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable {M : SheafOfModules.{0} R} {n m : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable {I : Type} [Fintype I] (x : I → (under M).H q)
variable (h : Function.Bijective (FrameDomain.matrix u q c p x))
variable (hp : p ∈ V) (s : GlobalFrame.Stable u q c d x V)
variable (hj : P p ≠ ⊤)

variable (U : Y → Ideals S) (k : ∀ y, Local (U y)) (j : ∀ y, U y y ≠ ⊤)
variable (hr : Coherent S (SheafOfModules.unit S))
include c a b hf hM

include hj in
theorem independent_of_ideal (k : Local Q) (e : Q p ≠ ⊤) :
    Function.Bijective (combine u q p d l x) ↔ Function.Bijective (combine u q p d k x) :=
  (basis u q c p d l a b hf hM x hj).trans (basis u q c p d k a b hf hM x e).symm

include j

theorem frame_on :
    LocalRank.Frame (FibreFrame.onOpen u q x V) ↔
      ∀ y ∈ V, Function.Bijective (combine u q y d (k y) x) := by
  constructor
  · intro h y hy
    exact (frame_iff u q c y d (k y) a b hf hM x (j y)).mpr ⟨V,hy,h⟩
  intro t
  exact GlobalFrame.frame_of_local u q c x fun y hy =>
    (frame_iff u q c y d (k y) a b hf hM x (j y)).mp (t y hy)

theorem nonspanning :
    AnalyticSubset B {y | ¬ Function.Surjective (combine u q y d (k y) x)} := by
  have e (y : Y) := generating u q c y d (k y) a b hf hM x (j y)
  simp only [e]
  exact FrameDomain.missing_analytic u q c a b hf hM x

include hr in
theorem nonbasis :
    AnalyticSubset B {y | ¬ Function.Bijective (combine u q y d (k y) x)} := by
  have e (y : Y) := basis u q c y d (k y) a b hf hM x (j y)
  simp only [e]
  exact FrameDomain.fails_analytic u q c a b hf hM hr x
end Oka.Grauert.FormalDetection
