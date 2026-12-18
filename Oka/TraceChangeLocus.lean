module

public import Oka.TraceChangeUniversal
public import Oka.FlatFamilyLocus
public import Oka.FlatFamilySimultaneous

/-! Analytic non-surjectivity locus and simultaneous specialization in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase ProperBase IdealFamily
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

include c a b hf hM hr

theorem simultaneous (k : FlatAlong u M p d) :
    p ∉ ImageRank.singular u M ↔ ∀ i, Good u i p d M := by
  simp only [FlatFamily.simultaneous u c d a b hf hM hr p k,
    FlatFamily.bijective_iff u c d a b hf hM hr p k,good_iff u _ c p d a b hf hM hr k]

variable (hc : (D.map ⊤).comp c = b.scalars) (flat : ∀ x, FlatOver u M d x)
include hc flat

theorem failure :
    AnalyticSubset B {y | ¬ Good u q y d M} := by
  have t (y : Y) := good_iff u q c y d a b hf hM hr (fun x _ => flat x)
  simp only [t]
  exact FlatFamily.degree_nonsurjective u c d a b hf hM hc flat hr q

theorem isOpen_good : IsOpen {y | Good u q y d M} :=
  isClosed_compl_iff.mp (failure u q c d a b hf hM hr hc flat).closed

theorem near (t : Good u q p d M) :
    ∀ᶠ y in 𝓝 p, ∀ (P : Ideals S), Local P →
      Reduces u.σ y q (P y) (proj d (IdealFamily.pulled u P) M) :=
  Filter.Eventually.mono ((isOpen_good u q c d a b hf hM hr hc flat).mem_nhds t)
    fun y hy => (universal u q c y d a b hf hM hr (fun x _ => flat x)).mp hy
end Oka.Grauert.TraceChange
