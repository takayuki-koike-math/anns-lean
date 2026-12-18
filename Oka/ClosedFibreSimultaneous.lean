module

public import Oka.ClosedFibreUniform
public import Oka.TraceChangeLocus

/-! On a reduced base the entire dimension sequence is locally constant precisely on the simultaneous locally free locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ClosedFibre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase _root_.Oka.Grauert.Perfect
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

include a b hf hM hc flat hr hD

theorem simultaneous (p : Y) :
    (∀ᶠ y in 𝓝 p, ∀ q, h u M c d q y = h u M c d q p) ↔ p ∉ ImageRank.singular u M := by
  rw [TraceChange.simultaneous u c p d a b hf hM hr (fun x _ => flat x)]
  constructor
  · intro t q
    exact ((adjacent u c d a b hf hM hc flat hr hD q p).mp (t.mono fun _ hy => hy q)).1
  intro t
  obtain ⟨m,w⟩ := finite_sum u c d a b hf hM hc flat p
  have v (i : Fin m) : ∀ᶠ y in 𝓝 p, h u M c d i.val y = h u M c d i.val p :=
    (adjacent u c d a b hf hM hc flat hr hD i.val p).mpr ⟨t _,fun _ _ => t _⟩
  filter_upwards [w,Filter.eventually_all.mpr v] with y hy hq q
  by_cases e : q < m
  · exact hq ⟨q,e⟩
  · exact (hy.1 q (le_of_not_gt e)).trans (w.self_of_nhds.1 q (le_of_not_gt e)).symm

theorem simultaneous_ideals (p : Y) :
    (∀ᶠ y in 𝓝 p, ∀ q, h u M c d q y = h u M c d q p) ↔
      ∀ q (P : Ideals S) (l : Local P), Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  rw [simultaneous u c d a b hf hM hc flat hr hD,
    TraceChange.simultaneous u c p d a b hf hM hr (fun x _ => flat x)]
  exact forall_congr' fun q => TraceIdeal.test u q c p d a b hf hM hr (fun x _ => flat x)
end Oka.Grauert.ClosedFibre
