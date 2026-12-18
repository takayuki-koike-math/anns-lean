module

public import Oka.FormalInterpolationPoint

/-! A closed discrete set admits a single frame from global cohomology exactly when the higher image is locally free of the specified rank there. -/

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

include c d a b hs hf hM r

theorem common_iff (m : ℕ) :
    (∃ (x : Fin m → (under M).H q) (U : Opens Y), E ⊆ U ∧
      LocalRank.Frame (FibreFrame.onOpen u q x U)) ↔
      ∀ y ∈ E, FreeNear (Parameter.image u M q) y m := by
  constructor
  · rintro ⟨x,U,j,h⟩ y hy
    exact ⟨U,j hy,Fin m,inferInstance,Fintype.card_fin m,
      ⟨trivialization (FibreFrame.onOpen u q x U) h⟩⟩
  intro g
  have rank (y : E) := FormalFree.of_near u q c y.val d (TraceFormal.point_local D b y.val)
    a b hf hM (g y.val y.property)
  let w (y : E) := (rank y).some
  have t (y : E) := FormalFree.is_basis u q y.val d (TraceFormal.point_local D b y.val) (w y)
  obtain ⟨x,U,i,f,_⟩ := point u q c d a b hs hf hM r (fun _ => 1) (fun y => w y) t
  exact ⟨x,U,i,f⟩

theorem common_formal (m : ℕ) (hj : ∀ y : E, A' y y.val ≠ ⊤) :
    (∃ (x : Fin m → (under M).H q) (U : Opens Y), E ⊆ U ∧
      LocalRank.Frame (FibreFrame.onOpen u q x U)) ↔
      ∀ y : E, FormalFree.Rank u q y.val d (lA y) M m := by
  rw [common_iff u q c d a b hs hf hM r m]
  exact ⟨fun h y => FormalFree.of_near u q c y.val d (lA y)
      a b hf hM (h y.val y.property),
    fun h y hy => (FormalFree.rank_iff u q c y d (lA ⟨y,hy⟩) a b hf hM (hj ⟨y,hy⟩) m).mp
      (h ⟨y,hy⟩)⟩
end Oka.Grauert.FormalInterpolation
