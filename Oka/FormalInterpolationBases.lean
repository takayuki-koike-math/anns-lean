module

public import Oka.FormalInterpolationScalar

/-! Approximating formal bases by the same global cohomology classes with prescribed, nonuniform precision. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower StalkRing CompletedAction LocalRank FormalFree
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
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B) (hs : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable (r : Remmert.Isolated E) (A' : E → Ideals S)
variable (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val))
variable (lA : ∀ y : E, Local (A' y)) (n : E → ℕ)
variable {I : Type} [Fintype I]
variable (hj : ∀ y : E, A' y y.val ≠ ⊤)
variable (w : ∀ y : E, I → threads u q y.val d M (lA y))
variable (t : ∀ y : E, FormalFree.Basis u q y.val d (lA y) (w y))

include a b hs hf hM r hA hj t

theorem bases :
    ∃ x : I → (under M).H q, ∀ y : E, Function.Bijective (FrameDomain.matrix u q c y.val x) ∧
      ∀ m ≤ n y, ∀ i, TraceInterpolation.jet u q y.val d (A' y) M m (x i) =
        ev u q y.val d M (lA y) m (w y i) := by
  let v := fun y : E =>
    FormalFree.vectors u q c y.val d (lA y) a b hf hM (w y)
  obtain ⟨x,hx⟩ := columns u q c a b hs hf hM r A' hA (fun y => max (n y) 1) v
  refine ⟨x,fun y => ?_⟩
  let _ := StalkRing.ring D y.val
  let _ := StalkRing.isLocal D b y.val
  let _ := StalkRing.noetherian D b y.val
  let _ : Module.Finite (stalk S y.val) (TraceTower.H u.σ y.val M q) :=
    TraceFamily.finite u q c y.val a b hf hM
  have h : Matches (A' y y.val) (v y) (TraceFrame.columns u q y.val x) (max (n y) 1) := hx y
  constructor
  · apply (TraceFrame.bijective u q c y.val hf x).mp
    exact FormalFree.lifting _ (v y) _ (hj y) (FormalFree.down _ _ _ h (le_max_right _ _))
      (FormalFree.vector_basis u q c y.val d (lA y) a b hf hM (w y) (t y))
  intro m hm i
  exact FormalFree.jet_eq u q c y.val d (lA y) a b hf hM (w y)
    (TraceFrame.columns u q y.val x) m
    (FormalFree.down _ _ _ h (hm.trans (le_max_left _ _))) i
end Oka.Grauert.FormalInterpolation
