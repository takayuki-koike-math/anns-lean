module

public import Oka.ClosedFibreAllQuotients

/-! One neighbourhood of the point controls vanishing in a prescribed set of degrees, simultaneously for all base ideals. -/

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

include a b hf hM hc flat hr

theorem bounded (p : Y) :
    ∀ᶠ y in 𝓝 p, ∀ i, h u M c d i y ≤ h u M c d i p := by
  obtain ⟨m,t⟩ := finite_sum u c d a b hf hM hc flat p
  have w (i : Fin m) : ∀ᶠ y in 𝓝 p, h u M c d i.val y ≤ h u M c d i.val p := by
    have e := (jump u c d a b hf hM hc flat hr i.val (h u M c d i.val p + 1)).closed.isOpen_compl
    have hp : p ∈ {y | h u M c d i.val p + 1 ≤ h u M c d i.val y}ᶜ := Nat.not_succ_le_self _
    filter_upwards [e.mem_nhds hp] with y v
    exact Nat.le_of_not_gt v
  filter_upwards [t,Filter.eventually_all.mpr w] with y hy z i
  by_cases hi : i < m
  · exact z ⟨i,hi⟩
  · rw [hy.1 i (le_of_not_gt hi)]
    exact Nat.zero_le _

theorem uniform (p : Y) :
    ∀ᶠ y in 𝓝 p, ∀ i, Subsingleton (H u M c d i p) →
      ∀ (P : Ideals S), Local P → Subsingleton (target f y (TraceIdeal.cut u d P M) i) := by
  filter_upwards [bounded u c d a b hf hM hc flat hr p] with y e i hi
  apply (quotients u c d a b hf hM hc hr i y (fun x _ => flat x)).mp
  apply (dim_zero u c d a b hf hM hc i y).mp
  exact Nat.eq_zero_of_le_zero ((e i).trans_eq ((dim_zero u c d a b hf hM hc i p).mpr hi))

theorem uniform_tail (q : ℕ) (p : Y) :
    (∀ i ≥ q, Subsingleton (target f p M i)) ↔
      ∀ᶠ y in 𝓝 p, ∀ i ≥ q, ∀ (P : Ideals S), Local P →
        Subsingleton (target f y (TraceIdeal.cut u d P M) i) := by
  refine ⟨fun e => ?_,fun e => (all_degrees u c d a b hf hM hc hr p (fun x _ => flat x) q).mpr
    e.self_of_nhds⟩
  have k := (tail u c d a b hf hM hc hr p (fun x _ => flat x) q).mpr e
  exact (uniform u c d a b hf hM hc flat hr p).mono fun _ w i hi => w i (k i hi)
end Oka.Grauert.ClosedFibre
