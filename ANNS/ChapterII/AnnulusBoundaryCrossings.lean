module

public import ANNS.ChapterII.AnnulusBoundaryBranches
public import ANNS.ChapterII.AnnulusBoundaryWinding

/-! # Exercise II.2(i). Evaluating an arbitrary Čech representative on the generator

A subdivision of the positive loop exists for every covering. For every such
subdivision, including the closing jump, the integer sum is exactly the image
of the derived cohomology class. No Leray condition or acyclicity of the
holomorphic sheaf is needed.
-/

@[expose] public section
noncomputable section

open ANNS.LineClass ANNS.AlgebraicTopology unitInterval CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
namespace ANNS.ChapterII.AnnularExponential

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext

variable {ι : Type} {U : ι → Opens base}

/-- N + 1 arcs. Only the first N + 2 times and N + 1 charts are used. -/
structure Subdivision (U : ι → Opens base) where
  N : ℕ
  t : ℕ → I
  j : ℕ → ι
  first : t 0 = 0
  last : t (N+1) = 1
  mono : ∀ i ≤ N, t i ≤ t (i+1)
  chart : ∀ i ≤ N, ∀ x ∈ Set.Icc (t i) (t (i+1)), traverse x ∈ U (j i)

theorem exists_subdivision (hu : iSup U = ⊤) : Nonempty (Subdivision U) := by
  let V (i : ι) := traverse ⁻¹' (U i : Set base)
  have ho (i : ι) : IsOpen (V i) := (U i).isOpen.preimage traverse_continuous
  have hc : Set.univ ⊆ ⋃ i, V i :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨pick hu (traverse x),pick_mem hu (traverse x)⟩
  obtain ⟨t,ht,hm,⟨N,hN⟩,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho hc
  choose j hj using hs
  exact ⟨N,t,j,ht,hN (N+1) (Nat.le_succ _),fun i _ ↦ hm (Nat.le_succ i),
    fun i _ _ hx ↦ hj i hx⟩

namespace Subdivision

variable (P : Subdivision U)

def sum (a : A (GX base ℤ) U 1) : ℤ :=
  (∑ i ∈ Finset.range P.N,
      Transition.value a (P.j i) (P.j (i+1)) (traverse (P.t (i+1)))) +
    Transition.value a (P.j P.N) (P.j 0) (traverse 0)

theorem start (i : ℕ) (hi : i ≤ P.N) : traverse (P.t i) ∈ U (P.j i) :=
  P.chart i hi _ (Set.left_mem_Icc.mpr (P.mono i hi))

theorem finish (i : ℕ) (hi : i ≤ P.N) : traverse (P.t (i+1)) ∈ U (P.j i) :=
  P.chart i hi _ (Set.right_mem_Icc.mpr (P.mono i hi))

theorem sum_branches (a : A (GX base ℤ) U 1) (b : A CS U 0)
    (he : cm U (ExponentialSequence.incl base) 1 a = d CS U 0 b) :
    (P.sum a : ℂ) = crossings P.N P.t (fun i x ↦ branch b (P.j i) (traverse x)) := by
  have h₀ := P.start 0 (Nat.zero_le _)
  have h₁ := P.finish P.N le_rfl
  rw [P.first] at h₀
  rw [P.last,traverse_closed] at h₁
  rw [sum,Int.cast_add,Int.cast_sum,crossings,traverse_closed]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (branch_jump a b he _ _ _ h₁ h₀)
  intro i hi
  exact branch_jump a b he _ _ _ (P.finish i (Nat.le_of_lt (Finset.mem_range.mp hi)))
    (P.start (i+1) (Finset.mem_range.mp hi))

theorem sum_winding (f : CU) (a : A (GX base ℤ) U 1) (b : A CS U 0)
    (hf : cm U (ExponentialSequence.exponential base) 0 b = augmentation CT U f)
    (he : cm U (ExponentialSequence.incl base) 1 a = d CS U 0 b) :
    P.sum a = -wind (sectionMap f) := by
  apply Int.cast_injective (α := ℂ)
  rw [P.sum_branches a b he,Int.cast_neg]
  refine exercise_II_2_i_crossings (around (sectionMap f)) (around_closed _) _ _ _
    P.first P.last P.mono ?_ ?_
  · intro i hi x hx
    exact ((branch_continuous b (P.j i) _ (P.chart i hi x hx)).comp
      traverse_continuous.continuousAt).continuousWithinAt
  · intro i hi x hx
    exact branch_exp f b hf (P.j i) _ (P.chart i hi x hx)

/-- Thus positive evaluation agrees with the Appendix on every representative.
In particular, the sum is independent of the chosen logarithms and subdivision. -/
theorem positive_kappa (hu : iSup U = ⊤) (a : A (GX base ℤ) U 1)
    (ha : d (GX base ℤ) U 1 a = 0) :
    positive (kappa (GX base ℤ) 1 hu (cl a ha)) = P.sum a := by
  obtain ⟨f,b,hf,he,hk⟩ := continuous_branches hu a ha
  rw [hk,P.sum_winding f a b hf he]
  exact evaluate_deltaC f

theorem holomorphic_sum (hu : iSup U = ⊤) (f : HU) (a : A (GX base ℤ) U 1)
    (ha : d (GX base ℤ) U 1 a = 0)
    (he : kappa (GX base ℤ) 1 hu (cl a ha) = delta f) :
    P.sum a = -wind (holomorphicMap f) := by
  rw [← P.positive_kappa hu a ha,he]
  exact exercise_II_2_i f

end Subdivision

end ANNS.ChapterII.AnnularExponential
