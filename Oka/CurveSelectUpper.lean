module

public import Oka.CurveSelectTest

/-! Upward-closed conditions on stratified data and semicontinuity by a single disc criterion. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 121000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)

variable {D : Type} [Preorder D] {J : X → D}

theorem near_le_iff_disc (a : Stratified X J) :
    (∀ᶠ x in 𝓝 p, J x ≤ J p) ↔ discTest J (· ≤ ·) p :=
  eventual_iff_disc a _ le_rfl

theorem increasing_analytic (a : Stratified X J) (b : ∀ p, discTest J (· ≤ ·) p)
    (P : D → Prop) (m : ∀ x y, x ≤ y → P x → P y) :
    AnalyticSubset X.A {x | P (J x)} := by
  refine (disc_analytic_iff (a.test P)).mpr fun γ t => ?_
  obtain ⟨z,r,v⟩ := ((b _ γ rfl).and_eventually eventually_mem_nhdsWithin).exists
  exact m _ _ r (t z v)

theorem level_analytic (a : Stratified X J) (b : ∀ p, discTest J (· ≤ ·) p)
    (r : D) : AnalyticSubset X.A {x | r ≤ J x} :=
  increasing_analytic a b (r ≤ ·) (fun _ _ u v => v.trans u)

theorem disc_upper_at (a : Stratified X J) (b : discTest J (· ≤ ·) p) :
    UpperSemicontinuousAt J p := by
  intro y r
  filter_upwards [(near_le_iff_disc a).mpr b] with x e using e.trans_lt r

theorem disc_upper (a : Stratified X J) (b : ∀ p, discTest J (· ≤ ·) p) :
    UpperSemicontinuous J :=
  fun x => disc_upper_at a (b x)
end Oka.Grauert.AnalyticSpace.CurveSelection
