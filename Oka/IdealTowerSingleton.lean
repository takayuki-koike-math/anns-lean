module

public import Oka.IdealTowerCriterion
public import Oka.DiscreteAnalytic

/-! For a singleton, the global coefficient quotient gives an equivalent test with no Stein hypothesis. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase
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
variable (hr : Coherent S (SheafOfModules.unit S))
variable {P Q : Ideals S} {v : M ⟶ N}

omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem along_point (D : Thickening S B) :
    Components.along D {p} p = maximal D p := by
  ext x
  obtain ⟨U,_,i,s,rfl⟩ := StalkRing.repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [Components.along_iff]
  change _ ↔ StalkRing.eval D p (StalkRing.germ S i s) = 0
  rw [StalkRing.eval_germ]
  refine ⟨fun h => h.self_of_nhds i rfl,fun h => Filter.Eventually.of_forall ?_⟩
  rintro y hy (rfl : y = p)
  exact h

variable (k : FlatAlong u M p d)
include a b hf hM hr k

theorem singleton_iff :
    Function.Surjective (pushMap u q c p (toClosed u d {p} M)) ↔
    Function.Surjective (FlatFamily.beta u M c a b q p) := by
  have h := b.analytic_finite (Set.finite_singleton p)
  exact local_maximal u q c p d a b hf hM hr k (closed_coherent u d b h hM)
    (IdealFamily.analytic D b h) (closed_presentation u d b h hM.1) (along_point p D)

theorem singleton_presents :
    Presents c (Components.along D {p}) (higher u q (toClosed u d {p} M)) ↔
    Function.Surjective (FlatFamily.beta u M c a b q p) := by
  refine ⟨fun h => (singleton_iff u q c p d a b hf hM hr k).mp (h.at_stalk c p).1,fun t => ?_⟩
  apply closed_change u q c d a b hf hM hr (b.analytic_finite (Set.finite_singleton p))
  · rintro y (rfl : y = p)
    exact k
  · rintro y (rfl : y = p)
    exact t
end Oka.Grauert.IdealFamily
