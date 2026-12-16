module

public import ANNS.ChapterII.PrimitiveSmallEdge

/-! # ANNS II.3.84. The two edge cocycles differ by one global potential on all subordinate edges. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open OrderedCech.TopologicalComparison.DegreeOne
open SmoothSingular Bundle NativeIdentityFlat NativeIdentityCanonical
open scoped ContDiff Manifold Simplicial
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] {κ : Type} (U : κ → Opens M)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (hU : Good U) (D : SmoothBundle.AdaptedCenters (E := E)
      (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))) (hu : iSup U = ⊤)


theorem small_potential (a : ScalarForm E U) (b : A (GX M ℂ) U 1)
    (hb : d (GX M ℂ) U 1 b = 0)
    (he : example_3_84 E U hU (ScalarClass E U a) = cl b hb)
    (c : ComplexCycles M) (hc : singularToCech hu hU ℂ 1 (complexClass c) = cl b hb) :
    ∃ w : M → ℂ, ∀ (σ : Simplex E M 1) (i : κ), (∀ x, σ.val x ∈ U i) →
      periodEdge E U D hu a σ - c.val (ordinary σ) = w (vertex E σ 0) - w (vertex E σ 1) := by
  obtain ⟨f,hf,hf'⟩ := example_3_84_representatives E U hU a b hb he
  obtain ⟨v,hv,hp⟩ := potentials hu hU b hb (restrictCoefficients c)
    (by rw [singularClass_eq]; exact hc)
  let w (x : M) := value E U f (pick hu x) x + v (pick hu x) x
  have hw (x : M) (i : κ) (hi : x ∈ U i) : w x = value E U f i x + v i x := by
    have hx := pick_mem hu x
    have h : x ∈ OrderedCech.meet U ![pick hu x,i] := by
      intro k
      fin_cases k
      · exact hx
      · exact hi
    have e : v i x - v (pick hu x) x = value E U f (pick hu x) x - value E U f i x :=
      (hv _ _ _ hx hi).trans ((entry_eq b ![pick hu x,i] ⟨x,h⟩).trans (hf' _ _))
    unfold w
    linear_combination -e
  refine ⟨w,fun σ i hi ↦ ?_⟩
  have e : periodEdge E U D hu a σ =
      value E U f i (vertex E σ 0) - value E U f i (vertex E σ 1) :=
    integral_primitive E U D a f hf σ i hi
  rw [e,edge_value E U σ i hi c (v i) (hp i),hw _ i (vertex_mem E U σ 0 i hi),
    hw _ i (vertex_mem E U σ 1 i hi)]
  abel

end ANNS.ChapterII.Primitive
