module

public import Oka.SmoothCurveJump

/-! Grauert's constant dimension criterion over curves in one degree, with the converse accounting for the next higher image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {g : Map A B f}
variable (u : Layers.Lift T (unthick B) g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (P : Family (unthick B)) (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
variable (n : ∀ y, (P.equations y).list.length = 1)

include a b hf hM k n

theorem of_constant {j : ℕ} (e : ∀ᶠ y in 𝓝 p, number u M q b.scalars P y = j) :
    Function.Bijective (beta u M q b.scalars P a p) := by
  apply (equality_iff u M q b.scalars p P a b hf hM d k n rfl).mp
  refine le_antisymm ?_ (size_le u M q b.scalars p P a b hf hM d k n rfl)
  have t := LocalRank.upper (unthick B) b.scalars _ b rfl
    (grauert_on_support u a b hf hM q) p
  obtain ⟨y,hy,he,ht⟩ := ((mem_closure_iff_frequently.mp
    (LocalBase.dense u M q a b hf hM p)).and_eventually (e.and t)).exists
  rw [e.self_of_nhds,← he,numbers u M q b.scalars y P a b hf hM d k hy]
  exact ht

theorem near_size (h : Function.Bijective (beta u M q b.scalars P a p)) :
    ∀ᶠ y in 𝓝 p, number u M q b.scalars P y =
      LocalRank.size (unthick B) b.scalars (Parameter.image u M q) y := by
  filter_upwards [(comparison_open u M q b.scalars P a b hf hM d k n).mem_nhds h]
    with y hy
  exact (equality_iff u M q b.scalars y P a b hf hM d k n rfl).mpr hy

theorem constant_iff (j : ℕ) :
    (∀ᶠ y in 𝓝 p, number u M q b.scalars P y = j) ↔
      LocalRank.FreeNear (Parameter.image u M q) p j ∧
      ∃ r, LocalRank.FreeNear (Parameter.image u M (q+1)) p r := by
  rw [← LocalRank.constant_iff (unthick B) b.scalars _ p b rfl (fun _ => Function.injective_id)
    (grauert_on_support u a b hf hM q).1 j,
    ← beta_iff u M q b.scalars p P a b hf hM d k n]
  constructor
  · intro t
    have h := of_constant u M q p a b hf hM P d k n t
    exact ⟨((near_size u M q p a b hf hM P d k n h).and t).mono
      (fun _ e => e.1.symm.trans e.2),h⟩
  · rintro ⟨e,h⟩
    exact ((near_size u M q p a b hf hM P d k n h).and e).mono
      fun _ t => t.1.trans t.2
end Oka.Grauert.SmoothCurve
