module

public import Oka.DimensionVectorMinimumVector

/-! The sum of all fibre dimensions controls simultaneous local freeness and has a sharp generic minimum along each irreducible analytic subset. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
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

variable (M) in
abbrev total (p : Y) := ∑ᶠ i, ClosedFibre.h u M c d i p

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem total_eq : total u M c d = count u M c d (fun _ => 1) := by
  funext p
  simp only [total,count,weighted,values,one_mul]

include a b hf hM hc flat hr

theorem total_jump (k : ℕ) : AnalyticSubset B {y | k ≤ total u M c d y} := by
  rw [total_eq]
  exact jump u c d a b hf hM hc flat hr _ _

include hD in
theorem total_min (p : Y) :
    (∀ᶠ y in 𝓝 p, total u M c d p ≤ total u M c d y) ↔ p ∉ ImageRank.singular u M := by
  rw [total_eq]
  exact positive u c d a b hf hM hc flat hr hD _ (fun _ => Nat.one_pos) p

theorem generic (e : AnalyticSubset B E) (r : AnalyticSets.Irreducible B E) :
    ∃ p ∈ E, (∀ y ∈ E, values u M c d p ≤ values u M c d y) ∧
      closure (E \ {y | total u M c d p + 1 ≤ total u M c d y}) = E ∧
      ∀ y ∈ E, total u M c d y = total u M c d p ↔ values u M c d y = values u M c d p := by
  obtain ⟨p,hp,t⟩ := attains (h := values u M c d)
    (ClosedFibre.jump u c d a b hf hM hc flat hr)
    (finite u c d a b hf hM hc flat) (ClosedFibre.bounded u c d a b hf hM hc flat hr) r
  refine ⟨p,hp,t,r.dense b e (total_jump u c d a b hf hM hc flat hr _)
    (fun h => Nat.not_succ_le_self _ (h hp)),?_⟩
  intro y hy
  rw [total_eq]
  have w := (finite u c d a b hf hM hc flat y).choose_spec
  exact ⟨fun a => funext fun i =>
    ((weighted_eq_iff (fun _ => 1) w (t y hy)).mp a.symm i Nat.one_pos).symm,
    fun a => congrArg (weighted (fun _ => 1)) a⟩
end Oka.Grauert.DimensionVector
