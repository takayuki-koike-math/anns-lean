module

public import ANNS.ChapterII.PrimitivePartition
public import ANNS.ChapterI.IntegerSmoothSingularChains

/-! # ANNS II.3.84. Evaluation on small integral smooth singular cycles

The chain and its boundary are the actual integer chains from Chapter I.
Choose a cover index at each vertex and on each edge in the support. The two
transition terms at the endpoints of that edge have opposite signs. Their
weighted sum is independent of all these labels.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000

open Set Function TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ChapterII.Primitive

open OrderedCech.TopologicalComparison

open OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat

variable (E : Type*) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M) (hU : Good U)
open SmoothSingular Bundle

variable (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (hu : iSup U = ⊤)

def periodEdge (a : ScalarForm E U) (σ : Simplex E M 1) : ℂ :=
  openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D (ambient U)
    σ (fun x ↦ hu.ge (show σ.val x ∈ (⊤ : Opens M) from trivial)) a.val

def evaluateEdge (z : A (GX M ℂ) U 1) (l : M → κ) (j : Simplex E M 1 → κ)
    (σ : Simplex E M 1) : ℂ :=
  zeroExtend U z (j σ) (l (vertex E σ 0)) (vertex E σ 0) -
    zeroExtend U z (j σ) (l (vertex E σ 1)) (vertex E σ 1)

theorem example_3_84_integer_period
    (a : ScalarForm E U) (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)
    (he : example_3_84 E U hU (ScalarClass E U a) = cl z hz)
    (s : IntegerSmoothSingular.Chain (E := E) (M := M) 1) (hs : IntegerSmoothSingular.boundary s = 0)
    (l : M → κ) (hl : ∀ x, x ∈ U (l x)) (j : Simplex E M 1 → κ)
    (hj : ∀ σ ∈ s.support, ∀ x, σ.val x ∈ U (j σ)) :
    Finsupp.linearCombination ℤ (periodEdge E U D hu a) s =
      Finsupp.linearCombination ℤ (evaluateEdge E U z l j) s := by
  obtain ⟨f,hf,hz'⟩ := example_3_84_representatives E U hU a z hz he
  let p (v : Simplex E M 0) :=
    value E U f (l (v.val SimplexCurrents.zeroPoint)) (v.val SimplexCurrents.zeroPoint)
  let P := Finsupp.linearCombination ℤ p
  have delta (σ : Simplex E M 1) :
      P (IntegerSmoothSingular.simplexBoundary σ) = p (face σ 0) - p (face σ 1) := by
    rw [IntegerSmoothSingular.simplexBoundary,Fin.sum_univ_two]
    simp only [Fin.val_zero,pow_zero,
      one_smul,Fin.val_one,pow_one,neg_one_smul,map_add,map_neg,P,Finsupp.linearCombination_single,
      sub_eq_add_neg]
  have hp (σ : Simplex E M 1) (hσ : σ ∈ s.support) (k : Fin 2) :
      zeroExtend U z (j σ) (l (vertex E σ k)) (vertex E σ k) =
        value E U f (j σ) (vertex E σ k) - p (face σ k) := by
    have h : vertex E σ k ∈ OrderedCech.meet U ![j σ,l (vertex E σ k)] := by
      intro i
      fin_cases i
      · exact vertex_mem E U σ k (j σ) (hj σ hσ)
      · exact hl _
    rw [zeroExtend,dite_eq_left h]
    exact hz' ![j σ,l (vertex E σ k)] ⟨_,h⟩
  apply sub_eq_zero.mp
  calc
    _ = P (IntegerSmoothSingular.boundary s) := by
      have bd : IntegerSmoothSingular.boundary s =
          ∑ σ ∈ s.support, s σ • IntegerSmoothSingular.simplexBoundary σ :=
        Finsupp.linearCombination_apply ..
      rw [bd,Finsupp.linearCombination_apply,Finsupp.linearCombination_apply]
      simp only [Finsupp.sum,map_sum,map_smul,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun σ hσ ↦ ?_)
      have h : periodEdge E U D hu a σ =
          value E U f (j σ) (vertex E σ 0) - value E U f (j σ) (vertex E σ 1) :=
        integral_primitive E U D a f hf σ (j σ) (hj σ hσ)
      rw [← smul_sub,h,evaluateEdge,hp σ hσ,hp σ hσ,delta]
      congr 1
      abel
    _ = 0 := by rw [hs,map_zero]

end ANNS.ChapterII.Primitive
