module

public import Oka.DegreeGapUniform

/-! The locus of adjacent nonvanishing is analytic and contains every point of failure of simultaneous local freeness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DegreeGap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (c : ℂ →+* Coeff S ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
variable (hr : Coherent S (SheafOfModules.unit S)) (hD : ∀ V, Function.Injective (D.map V))
variable (p : Y) (k : FlatAlong u M p d) (q : ℕ)

variable (M) in
def overlap : Set Y := {y | ∃ i, 0 < ClosedFibre.h u M c d i y ∧ 0 < ClosedFibre.h u M c d (i+1) y}

include a b hf hM hc
omit [SecondCountableTopology Y] in
theorem outside : p ∉ overlap u M c d ↔ Separated u d p M := by
  change (¬ ∃ i, 0 < ClosedFibre.h u M c d i p ∧ 0 < ClosedFibre.h u M c d (i+1) p) ↔
    ∀ i, Subsingleton (ClosedFibre.H u M c d i p) ∨ Subsingleton (ClosedFibre.H u M c d (i+1) p)
  simp only [← ClosedFibre.dim_zero u c d a b hf hM hc,not_exists]
  exact forall_congr' fun _ => by omega

include flat hr
theorem analytic : AnalyticSubset B (overlap u M c d) := by
  apply DimensionVector.locus u c d a b hf hM hc flat hr
  rintro x y t ⟨i,r,s⟩
  exact ⟨i,r.trans_le (t i),s.trans_le (t (i+1))⟩

theorem uniform_off (e : p ∉ overlap u M c d) : Uniform u c d p M :=
  uniform u c d a b hf hM hc flat hr p ((outside u c d a b hf hM hc p).mp e)

theorem singular_subset : ImageRank.singular u M ⊆ overlap u M c d := by
  intro y hy
  exact by_contra fun e => (uniform_iff u c d a b hf hM hc flat hr y).mp
    (uniform_off u c d a b hf hM hc flat hr y e) hy
end Oka.Grauert.DegreeGap
