module

public import Oka.FrameDomainAnalytic

/-! The largest open set of simultaneous triviality and quotient comparison for the chosen classes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FrameDomain
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily LocalRank RegularSequence Stein.Thickening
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
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} (l : Local P)
variable [T2Space X] [T2Space Y] (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M)
variable {I : Type}
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hM : Coherent R M) (hc : (D.map ⊤).comp c = b.scalars)
variable (hr : Coherent S (SheafOfModules.unit S))
variable [Fintype I] (x : I → (under M).H q)
variable (flat : ∀ x, RegularSequence.FlatOver u M d x)

omit [T2Space X] [T2Space Y] [LocallyCompactSpace X] [LocallyCompactSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem restrict (h : GlobalFrame.Stable u q c d x V) (i : W ≤ V) :
    GlobalFrame.Stable u q c d x W :=
  ⟨FibreFrame.frame_mono u q x h.1 i,fun y hy => h.2 y (i hy)⟩

include a b hf hM hc hr flat

theorem largest :
    GlobalFrame.Stable u q c d x V ↔ V ≤ domain u q c d a b hf hM hc hr x flat := by
  have w := GlobalFrame.stable_iff u q c d a b hf hM hc hr flat (x := x) (E := (V : Set Y))
  constructor
  · intro h y hy
    exact w.mp ⟨V,Set.Subset.rfl,h⟩ y hy
  intro i
  obtain ⟨U,j,h⟩ := w.mpr (fun _ hy => i hy)
  exact restrict u q c d x h j

theorem stable :
    GlobalFrame.Stable u q c d x (domain u q c d a b hf hM hc hr x flat) :=
  (largest u q c d a b hf hM hc hr x flat).mpr le_rfl

theorem complement :
    AnalyticSubset B (domain u q c d a b hf hM hc hr x flat : Set Y)ᶜ :=
  obstruction u q c d a b hf hM hc hr x flat
end Oka.Grauert.FrameDomain
