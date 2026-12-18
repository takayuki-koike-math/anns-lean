module

public import Oka.AnalyticSetsIntersection

/-! The analytic closure exists globally on a complex analytic space and decreasing sequences of analytic sets are stationary on compacta. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable {T : Type} {Z L : Set Y}

variable (B) (E)
def closureSet : Set Y := ⋂ Z : {Z : Set Y // AnalyticSubset B Z ∧ E ⊆ Z}, Z.val

theorem subset_closure : E ⊆ closureSet B E :=
  fun _ hy => mem_iInter.mpr fun Z => Z.property.2 hy

variable {B E}

theorem closure_le (a : AnalyticSubset B Z) (i : E ⊆ Z) : closureSet B E ⊆ Z :=
  fun _ hy => mem_iInter.mp hy ⟨Z,a,i⟩

theorem closure_eq (h : AnalyticSubset B E) : closureSet B E = E :=
  Subset.antisymm (closure_le h Subset.rfl) (subset_closure B E)

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem analytic_closure : AnalyticSubset B (closureSet B E) :=
  arbitrary b _ (fun Z => Z.property.1)

theorem fixed : closureSet B E = E ↔ AnalyticSubset B E :=
  ⟨fun e => e ▸ analytic_closure (E := E) b,closure_eq⟩

theorem closure_mono (i : E ⊆ L) : closureSet B E ⊆ closureSet B L :=
  closure_le (analytic_closure b) (i.trans (subset_closure B L))

theorem descending (G : ℕ → Set Y) (a : ∀ n, AnalyticSubset B (G n))
    (m : Antitone G) (k : IsCompact E) :
    ∃ (n : ℕ) (V : Opens Y), E ⊆ V ∧
      ∀ l ≥ n, ∀ x ∈ V, x ∈ G l ↔ x ∈ ⋂ i, G i := by
  obtain ⟨F,V,i,e⟩ := compact b G a k
  refine ⟨F.sup id,V,i,fun l hl x hx => ⟨fun h => (e x hx).mpr
    (mem_iInter.mpr fun t => m ((Finset.le_sup (f := id) t.property).trans hl) h),
    fun h => mem_iInter.mp h l⟩⟩
end Oka.Grauert.AnalyticSets
