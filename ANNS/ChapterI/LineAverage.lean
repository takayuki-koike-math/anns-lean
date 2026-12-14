module

public import ANNS.ChapterI.LineExponential

/-! # Weighted sums of local complex functions on an open cover
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

variable {ι X : Type*} [TopologicalSpace X] {U : ι → Set X} {V : Set X}
  {f g : ι → X → ℂ} {x : X}

def avg (ρ : PartitionOfUnity ι X) (f : ι → X → ℂ) (x : X) :=
  ∑ i ∈ ρ.finsupport x,ρ i x • f i x

theorem avg_const (ρ : PartitionOfUnity ι X) (c : ℂ) (x : X) :
    avg ρ (fun _ _ ↦ c) x = c := by
  rw [avg,← Finset.sum_smul,ρ.sum_finsupport (mem_univ x),one_smul]

theorem avg_sub (ρ : PartitionOfUnity ι X) (f g : ι → X → ℂ) (x : X) :
    avg ρ f x - avg ρ g x = avg ρ (fun i y ↦ f i y - g i y) x := by
  simp only [avg,smul_sub,Finset.sum_sub_distrib]

theorem avg_add (ρ : PartitionOfUnity ι X) (f g : ι → X → ℂ) (x : X) :
    avg ρ f x + avg ρ g x = avg ρ (fun i y ↦ f i y + g i y) x := by
  simp only [avg,smul_add,Finset.sum_add_distrib]

theorem avg_eq {ρ : PartitionOfUnity ι X} (hs : ρ.IsSubordinate U)
    (a : ℂ) (h : ∀ i, x ∈ U i → f i x = a) : avg ρ f x = a := by
  calc
    _ = avg ρ (fun _ _ ↦ a) x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [h i (hs i (subset_tsupport _ ((ρ.mem_finsupport x).mp hi)))]
    _ = a := avg_const _ _ _

theorem avg_cont {ρ : PartitionOfUnity ι X} (ho : ∀ i,IsOpen (U i)) (hs : ρ.IsSubordinate U)
    (hf : ∀ i,ContinuousOn (f i) (V ∩ U i)) : ContinuousOn (avg ρ f) V := by
  intro x hx
  obtain ⟨s,W,hw,hw',hw''⟩ := PartitionOfUnity.exists_finset_nhds_support_subset hs ho x
  apply (continuousWithinAt_inter hw).mp
  have H : ContinuousOn (fun y ↦ ∑ i ∈ s, ρ i y • f i y) (V ∩ W) :=
    continuousOn_finsetSum _ (fun i hi ↦ (ρ i).continuous.continuousOn.smul
      ((hf i).mono (fun y hy ↦ ⟨hy.1,mem_iInter₂.mp (hw' hy.2) i hi⟩)))
  refine (H.congr (g := avg ρ f) ?_) x ⟨hx,mem_of_mem_nhds hw⟩
  intro y hy
  exact Finset.sum_subset (show ρ.finsupport y ⊆ s from fun i hi ↦
    hw'' y hy.2 ((ρ.mem_finsupport y).mp hi)) (by
      intro i _ hi
      have he : ρ i y = 0 := by simpa using hi
      rw [he,zero_smul])

/-- A continuous additive 1-cocycle is a difference of local primitives. -/
theorem split_additive {ρ : PartitionOfUnity ι X} (ho : ∀ i,IsOpen (U i)) (hs : ρ.IsSubordinate U)
    {a : ι → ι → X → ℂ} (ha : ∀ i j,ContinuousOn (a i j) (U i ∩ U j))
    (h : ∀ i j k x,x ∈ U i → x ∈ U j → x ∈ U k → a i k x - a j k x = a i j x) :
    ∃ b : ι → X → ℂ, (∀ i,ContinuousOn (b i) (U i)) ∧
      ∀ i j x,x ∈ U i → x ∈ U j → b i x - b j x = a i j x := by
  refine ⟨fun i ↦ avg ρ (a i),fun i ↦ avg_cont ho hs (ha i),?_⟩
  intro i j x hi hj
  rw [avg_sub]
  exact avg_eq hs _ (fun k hk ↦ h i j k x hi hj hk)

end ANNS.LineClass
