module

public import Oka.FormalInterpolationBases

/-! One neighbourhood of a closed discrete set carrying a frame with all prescribed finite-order conditions. -/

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

include a b hf hM

include c d in
theorem common (x : I → (under M).H q)
    (e : ∀ y : E, Function.Bijective (FrameDomain.matrix u q c y.val x)) :
    ∃ U : Opens Y, E ⊆ U ∧ LocalRank.Frame (FibreFrame.onOpen u q x U) := by
  obtain ⟨U,k,t,_⟩ := GlobalFrame.unite u q c x (E := E) (Z := fun _ => True) (by
    intro y hy
    have hy' : TraceFormal.pointIdeal D y y ≠ ⊤ := by
      rw [TraceFormal.pointIdeal,along_point]
      exact StalkModule.maximal_ne_top y D b
    have g := (FormalDetection.basis u q c y d (TraceFormal.point_local D b y) a b hf hM x hy').mpr
      (e ⟨y,hy⟩)
    obtain ⟨U,i,t⟩ := (FormalDetection.frame_iff u q c y d (TraceFormal.point_local D b y)
      a b hf hM x hy').mp g
    exact ⟨U,i,t,fun _ _ => trivial⟩)
  exact ⟨U,k,t⟩

include c hs r hA hj t in
theorem prescribed :
    ∃ (x : I → (under M).H q) (U : Opens Y), E ⊆ U ∧
      LocalRank.Frame (FibreFrame.onOpen u q x U) ∧
      ∀ y : E, ∀ m ≤ n y, ∀ i, TraceInterpolation.jet u q y.val d (A' y) M m (x i) =
        ev u q y.val d M (lA y) m (w y i) := by
  obtain ⟨x,hx⟩ := bases u q c d a b hs hf hM r A' hA lA n hj w t
  obtain ⟨U,k,s⟩ := common u q c d a b hf hM x (fun y => (hx y).1)
  exact ⟨x,U,k,s,fun y => (hx y).2⟩
end Oka.Grauert.FormalInterpolation
