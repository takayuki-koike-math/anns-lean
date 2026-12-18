module

public import Oka.FormalInterpolationOpen

/-! Pointwise formal basis interpolation and the exact criterion for a common frame of specified rank. -/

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

open TraceFormal

include a b hs hf hM r

include c t in
theorem stable (hc : (D.map ⊤).comp c = b.scalars)
    (hr : Coherent S (SheafOfModules.unit S)) (flat : ∀ z, RegularSequence.FlatOver u M d z)
    (s : ∀ y ∈ E, TraceChange.Good u q y d M)
    (j : ∀ y : E, A' y y.val ≠ ⊤) (hA : ∀ y : E, Locality.AtPoint D y.val (A' y y.val)) :
    ∃ (x : I → (under M).H q) (U : Opens Y), E ⊆ U ∧ GlobalFrame.Stable u q c d x U ∧
      ∀ y : E, ∀ m ≤ n y, ∀ i, TraceInterpolation.jet u q y.val d (A' y) M m (x i) =
        ev u q y.val d M (lA y) m (w y i) := by
  obtain ⟨x,hx⟩ := bases u q c d a b hs hf hM r A' hA lA n j w t
  let U := FrameDomain.domain u q c d a b hf hM hc hr x flat
  refine ⟨x,U,fun y hy => ?_,FrameDomain.stable u q c d a b hf hM hc hr x flat,
    fun y => (hx y).2⟩
  exact (FrameDomain.valid u q c y d a b hf hM hc hr x (fun z _ => flat z)).mpr
    ⟨s y hy,(hx ⟨y,hy⟩).1⟩

include c in
theorem point (w : ∀ y : E, I → threads u q y.val d M (point_local D b y.val))
    (e : ∀ y : E, FormalFree.Basis u q y.val d (point_local D b y.val) (w y)) :
    ∃ (x : I → (under M).H q) (U : Opens Y), E ⊆ U ∧
      LocalRank.Frame (FibreFrame.onOpen u q x U) ∧
      ∀ y : E, ∀ m ≤ n y, ∀ i, TraceInterpolation.pointJet u q y.val d M m (x i) =
        ev u q y.val d M (point_local D b y.val) m (w y i) := by
  have h (y : E) : Locality.AtPoint D y.val (pointIdeal D y.val y.val) := by
    rw [pointIdeal,along_point]
    exact Locality.maximal_atPoint D y.val
  have j (y : E) : pointIdeal D y.val y.val ≠ ⊤ := by
    rw [pointIdeal,along_point]
    exact StalkModule.maximal_ne_top y.val D b
  exact prescribed u q c d a b hs hf hM r (fun y => pointIdeal D y.val) h
    (fun y => point_local D b y.val) n j w e
end Oka.Grauert.FormalInterpolation
