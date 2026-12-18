module

public import Oka.TraceRadicalGeometry

/-! Restriction of compatible classes under germwise containment of the zero sets. -/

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

def restrict : threads u q p d M l →ₗ[StalkRing.stalk S p] threads u q p d M t :=
  prolong u q c p d a b hf hM l t j (into u q p d M t)

theorem restrict_into (x : H u.σ p M q) :
    restrict u q c p d a b hf hM l t j (into u q p d M l x) = into u q p d M t x :=
  prolong_into u q c p d a b hf hM l t j (into u q p d M t) x

theorem identity (j : Refines D p P P) :
    restrict u q c p d a b hf hM l l j = LinearMap.id :=
  unique u q c p d a b hf hM l l j _ _ (restrict_into u q c p d a b hf hM l l j)

theorem trans (e : Refines D p Q Z) :
    (restrict u q c p d a b hf hM t k e).comp (restrict u q c p d a b hf hM l t j) =
      restrict u q c p d a b hf hM l k (j.trans p e) := by
  apply unique u q c p d a b hf hM l k (j.trans p e)
  intro x
  rw [LinearMap.comp_apply,restrict_into,restrict_into,restrict_into]

theorem agrees (e : P ≤ Q) :
    restrict u q c p d a b hf hM l t j = TraceTower.map u q p d (𝟙 M) l t e := by
  apply unique u q c p d a b hf hM l t j
  intro x
  rw [restrict_into,map_into,TraceTower.induced_id]
end Oka.Grauert.TraceRadical
