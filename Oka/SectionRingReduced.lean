module

public import Oka.SectionRingLevel
public import Oka.EmbeddingDimension

/-! Algebraic reconstruction requires a dimension bound only on the reduction, independently of nilpotent embedding dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

theorem character_of_fibres (H : IsStein X.A) (s : I → X.A.Global)
    (k : ∀ p, IsCompact (X.A.tuple s ⁻¹' {p})) (a : Obj X →ₐ[ℂ] ℂ) :
    ∃! x : X, eval x = a := by
  choose u hu using fun i => X.T.map_surjective H X.coherent (s i)
  apply compact_level H a u
  have e : {x : X | ∀ i, eval x (u i) = a (u i)} =
      X.A.tuple s ⁻¹' {fun i => a (u i)} := by
    ext x
    change (∀ i, eval x (u i) = a (u i)) ↔ X.A.tuple s x = (fun i => a (u i))
    simp only [eval_eq,hu]
    exact ⟨funext,congrFun⟩
  rw [e]
  apply k

theorem bijective_of_fibres (H : IsStein Y.A) (s : I → Y.A.Global)
    (k : ∀ p, IsCompact (Y.A.tuple s ⁻¹' {p})) (X : AnalyticSpace) :
    Function.Bijective (fun f : X ⟶ Y => map f) :=
  ⟨injective H X,fun a => ((realize_iff H a).mpr fun x =>
    (character_iff H _).mp (character_of_fibres H s k ((eval x).comp a))).exists⟩

theorem eval_bijective (H : IsStein Y.A) (D : EmbeddingDimensionLE Y.A d) :
    Function.Bijective (eval (X := Y)) := by
  obtain ⟨s,h⟩ := H.proper_map (D.global H)
  exact ⟨eval_injective H,fun a => (character_of_fibres H s
    (fun _ => h.isCompact_preimage isCompact_singleton) a).exists⟩

theorem reduced_bijective (H : IsStein Y.A) (D : EmbeddingDimensionLE Y.A d)
    (X : AnalyticSpace) : Function.Bijective (fun f : X ⟶ Y => map f) := by
  obtain ⟨s,h⟩ := H.proper_map (D.global H)
  exact bijective_of_fibres H s (fun _ => h.isCompact_preimage isCompact_singleton) X
end Oka.Grauert.AnalyticSpace.SectionRing
