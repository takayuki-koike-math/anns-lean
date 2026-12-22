module

public import ANNS.ChapterIII.KazamaSectionCharts

/-! # ANNS III.2.199. The compact-open topology for functions read on two open charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 425000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}

section Two
variable {T P Q Z : Type} [TopologicalSpace T] [TopologicalSpace P]
    [TopologicalSpace Q] [TopologicalSpace Z]

theorem two_open_maps {p : P → Z} {q : Q → Z} (op : IsOpenMap p) (oq : IsOpenMap q)
    (cover : ∀ z, z ∈ range p ∨ z ∈ range q) {f : Z → ℂ}
    (h : Continuous (f ∘ p)) (k : Continuous (f ∘ q)) : Continuous f := by
  apply continuous_def.mpr
  intro B o
  have e : f ⁻¹' B = p '' ((f ∘ p) ⁻¹' B) ∪ q '' ((f ∘ q) ⁻¹' B) := by
    ext z
    constructor
    · intro hz
      rcases cover z with ⟨x,rfl⟩|⟨x,rfl⟩
      · exact Or.inl ⟨x,hz,rfl⟩
      exact Or.inr ⟨x,hz,rfl⟩
    rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩) <;> exact hx
  rw [e]
  exact (op _ (o.preimage h)).union (oq _ (o.preimage k))

theorem compact_open_two [LocallyCompactSpace P] [LocallyCompactSpace Q]
    (p : C(P,Z)) (q : C(Q,Z)) (op : IsOpenMap p) (oq : IsOpenMap q)
    (cover : ∀ z, z ∈ range p ∨ z ∈ range q) {f : T → C(Z,ℂ)}
    (h : Continuous (fun t => (f t).comp p))
    (k : Continuous (fun t => (f t).comp q)) : Continuous f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine two_open_maps ((IsOpenMap.id (X:=T)).prodMap op)
    ((IsOpenMap.id (X:=T)).prodMap oq) ?_ ?_ ?_
  · rintro ⟨t,z⟩
    rcases cover z with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact Or.inl ⟨(t,x),rfl⟩
    exact Or.inr ⟨(t,x),rfl⟩
  · exact continuous_eval.comp ((h.comp continuous_fst).prodMk continuous_snd)
  exact continuous_eval.comp ((k.comp continuous_fst).prodMk continuous_snd)

end Two

end ANNS.ChapterIII.Kazama.Suspension
