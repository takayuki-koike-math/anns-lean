module

public import Oka.PairedJumpHeight

/-! For arbitrary weights the selected comparison maps are indexed by the adjacent sums of weights. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector RegularSequence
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

theorem selected (w : ℕ → ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
      ∀ q, 0 < adjacent w q → TraceChange.Good u q p d M := by
  rw [count_minimum u c d a b hf hM hc flat hr]
  simp only [ClosedFibre.adjacent u c d a b hf hM hc flat hr hD]
  constructor
  · intro h q l
    unfold adjacent at l
    by_cases k : 0 < w q
    · exact (h q k).1
    · exact (h (q+1) (by omega)).2 q rfl
  intro h q k
  refine ⟨h q (by unfold adjacent; omega),?_⟩
  rintro i rfl
  exact h i (by unfold adjacent; omega)

theorem all_ideals (w : ℕ → ℕ) (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d w p ≤ count u M c d w y) ↔
      ∀ q, 0 < adjacent w q → ∀ (P : IdealFamily.Ideals S) (l : IdealFamily.Local P),
        Function.Bijective (TraceIdeal.reduce u q p d M l) := by
  rw [selected u c d a b hf hM hc flat hr hD]
  exact forall_congr' fun q => forall_congr' fun _ =>
    TraceIdeal.test u q c p d a b hf hM hr (fun x _ => flat x)

omit hD in
theorem even_iff_odd (p : Y) :
    (∀ᶠ y in 𝓝 p, count u M c d even p ≤ count u M c d even y) ↔
      (∀ᶠ y in 𝓝 p, count u M c d odd p ≤ count u M c d odd y) := by
  apply eventually_congr
  filter_upwards [parity u c d a b hf hM hc flat hr p] with y t
  obtain ⟨s,v,_⟩ := t
  omega
end Oka.Grauert.PairedJump
