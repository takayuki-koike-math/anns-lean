module

public import Oka.ConstructibleReducedTest
public import Oka.NormalizeRiemannSections
public import Oka.NormalizeModificationDense
public import Oka.AnalyticSpaceNormalizationMap
public import Oka.AnalyticSetsNull

/-! Riemann extension of a bounded indicator on the normalization gives an analytic representative for any union of open components. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 230000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Normalize
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}

theorem indicator_extension (a : AnalyticSubset X.A F) (d : Dense Fᶜ) (s : Normalize.Normal X.A)
    (t : ∀ x ∉ F, ∀ᶠ z in 𝓝 x, H z = H x) (B : α → Prop) :
    ∃ E, AnalyticSubset X.A E ∧ ∀ x ∉ F, x ∈ E ↔ B (H x) := by
  let u : X → ℂ := fun x => if B (H x) then 0 else 1
  have w (x : X) : Normalize.Off X.A F x u := by
    refine ⟨1,zero_le_one,Eventually.of_forall fun y hy => ⟨?_,?_⟩⟩
    · apply (hol_const X.atlas (u y)).congr
      filter_upwards [t y hy] with z e
      unfold u
      rw [e]
    · unfold u
      split <;> simp
  obtain ⟨v,hv,_⟩ := Normalize.riemann (U := ⊤) X.atlas a d (fun x _ => s x) (fun x _ => w x)
  refine ⟨_,analytic_zero X.A.trivialThickening X.atlas (fun _ : Unit => v),?_⟩
  intro x hx
  change (∀ _ : Unit, X.A.ev (⟨x,trivial⟩ : (⊤ : Opens X)) v = 0) ↔ _
  rw [hv _ hx]
  by_cases e : B (H x) <;> simp [u,e]

theorem analytic_test (a : AnalyticSubset X.A F) (d : Dense Fᶜ)
    (t : ∀ x ∉ F, ∀ᶠ z in 𝓝 x, H z = H x) (B : α → Prop) :
    ∃ E, AnalyticSubset X.A E ∧ ∀ x ∉ F, x ∈ E ↔ B (H x) := by
  let Z := Normalization.space X.atlas
  let i := Normalization.map X.atlas
  have n := Normalize.normalization X.atlas
  have w : ∀ z : Z, z ∉ i.base ⁻¹' F → ∀ᶠ u in 𝓝 z, H (i.base u) = H (i.base z) :=
    fun z r => i.base.hom.continuous.continuousAt.eventually (t _ r)
  obtain ⟨A,b,e⟩ := indicator_extension (X := Z) (H := fun z => H (i.base z))
    (analytic_preimage i.hol a) (n.modification.dense_preimage d) n.normal w B
  refine ⟨_,remmert i.hol Z.atlas X.atlas n.proper b,?_⟩
  intro x hx
  constructor
  · rintro ⟨z,h,rfl⟩
    exact (e z hx).mp h
  obtain ⟨z,rfl⟩ := Normalization.onto X.atlas x
  exact fun u => ⟨z,(e z hx).mpr u,rfl⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
