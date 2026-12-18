module

public import Oka.TraceRadicalBoundary

/-! Independence of nilpotent thickening and comparison at an isolated point of the zero set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRadical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily TraceTower TraceContinuity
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
variable (hn : ProperSupport f N) (hN : Coherent R N)
variable {F : SheafOfModules.{0} R} (hk : ProperSupport f F) (hF : Coherent R F)
variable {r s : ℕ}
variable (t : Local Q)
variable {Z : Ideals S} (k : Local Z) (j : Refines D p P Q)

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem same_radical (l : Local P) (D : Thickening S B) (b : Atlas B) (p : Y) :
    ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y ∈ zeros (IdealFamily.radical D P) := by
  rw [l.zeros_radical D b]
  exact Filter.Eventually.of_forall fun _ => Iff.rfl

def reduced :
    threads u q p d M l ≃ₗ[StalkRing.stalk S p]
      threads u q p d M (l.radical_local D b) :=
  equiv u q c p d a b hf hM l (l.radical_local D b) (same_radical l D b p)

theorem reduced_into (x : H u.σ p M q) :
    reduced u q c p d a b hf hM l (into u q p d M l x) =
      into u q p d M (l.radical_local D b) x :=
  equiv_into u q c p d a b hf hM l _ (same_radical l D b p) x

variable (isolated : ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y = p)
include isolated in
omit [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem point_germ :
    ∀ᶠ y in 𝓝 p, y ∈ zeros P ↔ y ∈ zeros (TraceFormal.pointIdeal D p) := by
  rw [TraceFormal.pointIdeal,zeros_along D isClosed_singleton]
  exact isolated

def at_point :
    threads u q p d M l ≃ₗ[StalkRing.stalk S p] TraceFormal.pointSystem u q p d b M :=
  equiv u q c p d a b hf hM l (TraceFormal.point_local D b p) (point_germ p isolated)

theorem at_point_into (x : H u.σ p M q) :
    at_point u q c p d a b hf hM l isolated (into u q p d M l x) =
      into u q p d M (TraceFormal.point_local D b p) x :=
  equiv_into u q c p d a b hf hM l _ (point_germ p isolated) x
end Oka.Grauert.TraceRadical
