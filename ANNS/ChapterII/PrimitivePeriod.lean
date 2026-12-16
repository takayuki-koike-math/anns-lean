module

public import ANNS.ChapterII.PrimitiveFunctions
public import ANNS.ChapterI.NativeIdentityPeriodDegreeZero

/-! # ANNS II.3.84. Period of a cycle of small smooth singular edges

The permutation records which edge follows each oriented edge. It may have
several orbits. Face 0 is the end and face 1 the start. The sum evaluates
the actual locally constant sections at the junctions, with the sign of A.1.5.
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

def vertex (σ : Simplex E M 1) (k : Fin 2) : M :=
  (face σ k).val SimplexCurrents.zeroPoint

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem vertex_mem (σ : Simplex E M 1) (k : Fin 2) (j : κ) (h : ∀ x, σ.val x ∈ U j) :
    vertex E σ k ∈ U j :=
  h ⟨SimplexCurrents.face 0 k SimplexCurrents.zeroPoint,
    SimplexCurrents.face_mem 0 k SimplexCurrents.zeroPoint.property⟩

def integral (a : ScalarForm E U) (σ : Simplex E M 1) (j : κ) (h : ∀ x, σ.val x ∈ U j) : ℂ :=
  openSimplexPeriod (cocycle M 1) (flat M 1) (atlas M 1 E) (transitions M 1) D (ambient U)
    σ (fun x ↦ le_iSup U j (h x)) a.val

theorem integral_primitive (a : ScalarForm E U) (f : Functions E U)
    (hf : deriv E U f = augmentation (atlas M 1 E) U 1 a.val)
    (σ : Simplex E M 1) (j : κ) (h : ∀ x, σ.val x ∈ U j) :
    integral E U D a σ j h = value E U f j (vertex E σ 0) - value E U f j (vertex E σ 1) := by
  let t := fun _ : Fin 1 ↦ j
  have hw (x) : σ.val x ∈ intersection U t := fun _ ↦ h x
  have he : NativeOpenFlat.d (cocycle M 1) (flat M 1) (atlas M 1 E) (intersection U t) 0 (f t) =
      augmentation (atlas M 1 E) U 1 a.val t := congrFun hf t
  unfold integral
  rw [openSimplexPeriod_congr _ _ _ _ _ _ (intersection U t) σ _ hw _
    (augmentation (atlas M 1 E) U 1 a.val t)
    (fun x ↦ (augmentation_apply _ U 1 _ t (hw x)).symm)]
  rw [← he,openSimplexPeriod_stokes,Fin.sum_univ_two,
    openSimplexPeriod_zero,openSimplexPeriod_zero]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul,sub_eq_add_neg]
  rfl

variable {ι : Type*} (σ : ι → Simplex E M 1) (j : ι → κ) (hσ : ∀ i x, (σ i).val x ∈ U (j i))
    (τ : Equiv.Perm ι) (ht : ∀ i, vertex E (σ i) 0 = vertex E (σ (τ i)) 1)

def junction (i : ι) : OrderedCech.meet U ![j i,j (τ i)] := by
  refine ⟨vertex E (σ i) 0,?_⟩
  intro k
  fin_cases k
  · exact vertex_mem E U _ _ _ (hσ i)
  · rw [ht i]
    exact vertex_mem E U _ _ _ (hσ (τ i))

theorem example_3_84_period [Fintype ι] (a : ScalarForm E U)
    (z : A (GX M ℂ) U 1) (hz : d (GX M ℂ) U 1 z = 0)
    (he : example_3_84 E U hU (ScalarClass E U a) = cl z hz) :
    (∑ i, integral E U D a (σ i) (j i) (hσ i)) =
      ∑ i, (z ![j i,j (τ i)]).val (junction E U σ j hσ τ ht i) := by
  obtain ⟨f,hf,hz'⟩ := example_3_84_representatives E U hU a z hz he
  have h (i : ι) :
      (z ![j i,j (τ i)]).val (junction E U σ j hσ τ ht i) =
        value E U f (j i) (vertex E (σ i) 0) -
        value E U f (j (τ i)) (vertex E (σ (τ i)) 1) := by
    rw [hz']
    exact congrArg (fun x ↦ value E U f (j i) (vertex E (σ i) 0) - value E U f (j (τ i)) x)
      (ht i)
  simp only [integral_primitive E U D a f hf,h,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp τ (fun i ↦ value E U f (j i) (vertex E (σ i) 1))]

end ANNS.ChapterII.Primitive
