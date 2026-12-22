module

public import Oka.CurveSelectSimultaneous
public import Oka.AnalyticSpaceTerminal

/-! The finitely many stratified values seen in every neighbourhood form the full set of values on a small neighbourhood. Each is realized on an entire punctured disc inside any prescribed neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite CategoryTheory.Limits Oka Oka.Grauert Oka.Transfer Oka.Stein Oka.AnalyticSheaf
open scoped Classical
namespace Oka.Grauert.AnalyticSpace.CurveSelection
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 110000
open AnalyticSpace AnalyticDimension AnalyticSets Constructible
open scoped ENat Topology
variable {X Y Z W : AnalyticSpace} {E F K S T : Set X} {p : X} {U : Opens X}
variable {d n : ℕ} {f : X ⟶ Y} (H : IsStein X.A)
variable {D : Type} {J : X → D} {v : D}

def valuesAt (J : X → D) (p : X) : Set D :=
  {v | p ∈ closure {x | J x = v}}

theorem values_mem (J : X → D) (p : X) : J p ∈ valuesAt J p := subset_closure rfl

theorem values_subset (e : E ∈ 𝓝 p) : valuesAt J p ⊆ J '' E := by
  intro w l
  obtain ⟨x,h,t⟩ := ((mem_closure_iff_frequently.mp l).and_eventually
    (show ∀ᶠ z in 𝓝 p, z ∈ E from e)).exists
  exact ⟨x,t,h⟩

variable (a : Stratified X J)
include a

theorem values_finite (p : X) : (valuesAt J p).Finite := by
  obtain ⟨B,c,e⟩ := exists_compact_mem_nhds p
  exact (a.finite c).subset (values_subset e)

theorem values_near (p : X) : ∀ᶠ x in 𝓝 p, J x ∈ valuesAt J p := by
  have h (w : D) : ∀ᶠ x in 𝓝 p, J x = w → w ∈ valuesAt J p := by
    by_cases e : w ∈ valuesAt J p
    · exact Eventually.of_forall fun _ _ => e
    have t : ∀ᶠ x in 𝓝 p, ¬ J x = w :=
      not_frequently.mp fun v => e (mem_closure_iff_frequently.mpr v)
    exact t.mono fun _ r l => (r l).elim
  filter_upwards [common_near a (fun w z => z = w → w ∈ valuesAt J p) h] with x q
  exact q _ rfl

theorem values_disc (h : v ∈ valuesAt J p) (e : E ∈ 𝓝 p) :
    ∃ γ : disc ⟶ X, γ.base center = p ∧ range γ.base ⊆ E ∧
      ∀ z, z ≠ center → J (γ.base z) = v := by
  by_cases l : J p = v
  · refine ⟨toPoint disc ≫ pointIn p,rfl,?_,fun _ _ => l⟩
    rintro _ ⟨z,rfl⟩
    exact mem_of_mem_nhds e
  exact disc_selection_within (a.test (· = v)) h l e
end Oka.Grauert.AnalyticSpace.CurveSelection
