module

public import Oka.JetInterpolationStage

/-! An all-orders criterion for interpolation, and finite thresholds uniform in the cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable {F : Set Y} (d : Remmert.Isolated F)
variable (J : ∀ y : F, Ideal (stalk S y.val)) (hJ : ∀ y, Locality.AtPoint D y.val (J y))
variable (P : ∀ y, Equations S y.val (J y)) (hp : ∀ y, (P y).closedAt D)
variable (n : F → ℕ)

include a b H hf hM d

theorem arbitrary_orders (z : data u q c b M F n) :
    (∃ x, evaluationMap u q c a b M F n x = z) ↔
      ∀ (y : F) (k : ℕ), z y ∈ (transition u M q c y.val (coordinates D b y.val) k (n y)).range := by
  constructor
  · intro t y k
    obtain ⟨v,hv⟩ := (range_iff u q c a b H hf hM d n z).mp t y
    exact ⟨_,(v.property k (n y)).trans hv⟩
  intro t
  apply (by_germs u q c a b H hf hM d n z).mpr
  intro y
  obtain ⟨r,e⟩ := estimates u M c y.val _ a (coordinates_closed D b y.val) b hf hM (n y)
  rw [toLevel,← (e r le_rfl q).2]
  exact t y r

theorem thresholds :
    ∃ r : F → ℕ, ∀ k : F → ℕ, r ≤ k → ∀ q, ∀ z : data u q c b M F n,
      (∃ x, evaluationMap u q c a b M F n x = z) ↔
        ∀ y : F, z y ∈ (transition u M q c y.val (coordinates D b y.val) (k y) (n y)).range := by
  choose r e using fun y : F =>
    estimates u M c y.val _ a (coordinates_closed D b y.val) b hf hM (n y)
  refine ⟨r,fun k hk q z => ?_⟩
  rw [by_germs u q c a b H hf hM d n z]
  apply forall_congr'
  intro y
  rw [(e y (k y) (hk y) q).2]
  rfl

omit d in
theorem uniform_stage (h : F.Finite) :
    ∃ r : ℕ, ∀ k ≥ r, ∀ q, ∀ z : data u q c b M F n,
      (∃ x, evaluationMap u q c a b M F n x = z) ↔
        ∀ y : F, z y ∈ (transition u M q c y.val (coordinates D b y.val) k (n y)).range := by
  have := h.to_subtype
  obtain ⟨r,e⟩ := thresholds u c a b H hf hM (Leray.isolated_of h.isClosed h.isDiscrete) n
  obtain ⟨m,hm⟩ := Finite.bddAbove_range r
  exact ⟨m,fun k hk => e (fun _ => k) (fun y => (hm (mem_range_self y)).trans hk)⟩
end Oka.Grauert.JetInterpolation
