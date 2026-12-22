module

public import ANNSUedaBridge.RossiDivisor

/-! # ANNS IV.6.15. Solving the germ equation from just one selected jet -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.ChapterIV.SmoothCurve
open AlgebraicGeometry AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion
open scoped Classical Manifold ContDiff
namespace RossiTest
open Functions
variable {X : Type} [TopologicalSpace X] {L : ComplexGeometry.Atlas X}
    {W U : Opens X} {V : Opens W} {C : Set X}

open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.GermCohomology
attribute [local instance] has_ext
variable {I : Type} {D : Panels C}
open Ueda Ueda.Geometry Ueda.Formal
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {J : Type} {Ω : Set X} {A : Cover C J Ω} {n : ℕ}
namespace PatchExtension
variable (S : D.Selection A) (h : IsClosed C) (w : W ≤ D.whole)

variable (e : SurfaceMatch L) (u : D.cycles) (b : S.Vertices)

variable (c : S.Factors)

theorem all_pairs (hc : divides (n:=n) S u b c) (t : Fin 2 → Ind S) :
    Multiple (R:=surface L W) (U:=(expand (X:=X) S h w).part t)
      (Subtype.val ⁻¹' C) (n+1) (errorTerm S h w e u b t) := by
  obtain ⟨i,j,rfl⟩ : ∃ i j,t = ![i,j] := ⟨t 0,t 1,by funext r; fin_cases r <;> rfl⟩
  rcases i with i|i
  · rcases j with j|j
    · exact window_multiple S h w e u b c hc i j
    exact away _ _ (fun x => (x.property 1).2)
  exact away _ _ (fun x => (x.property 0).2)

include h w e in
theorem exact_of_solution
    (cw : C ⊆ W) (m : IsComplexSpace (surface L W))
    (inj : Injective (Rossi.restriction m (Subtype.val ⁻¹' C) (scalars (surface L W)) (n+1) 1))
    (sol : u ∈ S.solutions n) : D.toGerm u = 0 := by
  obtain ⟨v,q,k⟩ := sol
  exact (expand S h w).zero_of_residual e u cw m inj (trial S h w e v)
    (all_pairs S h w e u v q k)

end PatchExtension
end RossiTest
end
end ANNS.ChapterIV.JetTopology
