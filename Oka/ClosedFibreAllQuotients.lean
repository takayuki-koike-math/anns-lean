module

public import Oka.ClosedFibreConstant

/-! Vanishing on one closed fibre forces simultaneous vanishing for all quotients by base ideals. -/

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

include a b hf hM hc hr

theorem quotients (q : ℕ) (p : Y) (k : FlatAlong u M p d) :
    Subsingleton (H u M c d q p) ↔
      ∀ (P : Ideals S), Local P → Subsingleton (target f p (TraceIdeal.cut u d P M) q) := by
  refine ⟨fun t P l => ?_,fun t => t _ (TraceFormal.point_local D b p)⟩
  obtain ⟨z,g⟩ := (vanishing u c d a b hf hM hc hr q p k).mp t
  have v := ((TraceChange.universal u q c p d a b hf hM hr k).mp g P l).1
  exact ⟨fun x y => by
    obtain ⟨x,rfl⟩ := v x
    obtain ⟨y,rfl⟩ := v y
    exact congrArg _ (z.elim x y)⟩

theorem all_degrees (p : Y) (k : FlatAlong u M p d) (q : ℕ) :
    (∀ i ≥ q, Subsingleton (target f p M i)) ↔
      ∀ i ≥ q, ∀ (P : Ideals S), Local P → Subsingleton (target f p (TraceIdeal.cut u d P M) i) := by
  rw [← tail u c d a b hf hM hc hr p k q]
  exact forall_congr' fun i => forall_congr' fun _ => quotients u c d a b hf hM hc hr i p k

include flat
theorem near_zero (q : ℕ) (p : Y) (t : Subsingleton (H u M c d q p)) :
    ∀ᶠ y in 𝓝 p, ∀ (P : Ideals S), Local P →
      Subsingleton (target f y (TraceIdeal.cut u d P M) q) := by
  have v := (dim_zero u c d a b hf hM hc q p).mpr t
  rw [dimensions u c d a b hf] at v
  have w := FlatFamily.near_vanishing u c d a b hf hM hc flat hr q p v
  rw [← dimensions u c d a b hf] at w
  exact w.mono fun y hy => (quotients u c d a b hf hM hc hr q y (fun x _ => flat x)).mp
    ((dim_zero u c d a b hf hM hc q y).mp hy)
end Oka.Grauert.ClosedFibre
