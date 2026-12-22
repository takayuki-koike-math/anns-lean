module

public import ANNS.ChapterIII.WeakOneExhaustion
public import ANNS.ChapterIII.CompletePshMetric

/-! # ANNS III.2.153. A complete Kähler metric from weak 1-completeness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}


theorem psh_exhaustion (m : IsComplexManifold R)
    (h : QComplete (example_2_31_i m) .weak 1) :
    ∃ v : R.space → ℝ, Fundamental.Metric.PshExhaustion m.chart.atlas v ∧ ∀ x, 1 ≤ v x := by
  obtain ⟨v,d,p,e,_,l⟩ := metric_input m h
  exact ⟨v,⟨d,p,e⟩,l⟩

theorem lemma_2_153 (m : IsComplexManifold R) (d : m.chart.atlas.Pure n)
    (h : QComplete (example_2_31_i m) .weak 1)
    (g : Fundamental.Metric d) (hg : g.Kahler) :
    letI := m.hausdorff
    ∃ G : Fundamental.Metric d, G.Complete ∧ G.Kahler := by
  let := m.hausdorff
  obtain ⟨v,hv,hl⟩ := psh_exhaustion m h
  have h₀ (x : R.space) : 1 ≤ v x + 0 := by rw [add_zero]; exact hl x
  exact ⟨g.ofExhaustion hv h₀,g.ofExhaustion_complete hv h₀,g.ofExhaustion_kahler hv h₀ hg⟩

end ANNS.ChapterIII.QConvexity
