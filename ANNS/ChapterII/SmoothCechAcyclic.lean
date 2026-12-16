module

public import ANNS.ChapterII.SmoothCechPrimitive

/-! # ANNS II.3.87. Positive cohomology of smooth complex-valued functions -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.SmoothExponentialSequence

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {E : Type*} {X : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] {ι : Type} {U : ι → Opens X} {n : ℕ}

variable (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ,E) X Set.univ)
variable (hρ : ρ.IsSubordinate fun j ↦ (U j : Set X))

theorem d_primitive (c : A (scalars E X) U (n+1)) (hc : d (scalars E X) U (n+1) c = 0) :
    d (scalars E X) U n (primitive ρ hρ c) = c := by
  funext t
  apply Subtype.ext
  funext p
  obtain ⟨x,hx⟩ := p
  suffices ev (d (scalars E X) U n (primitive ρ hρ c)) t x = ev c t x by
    rw [ev_of_mem _ _ hx,ev_of_mem _ _ hx] at this
    exact this
  rw [ev_diff _ t x hx]
  have e (i : Fin (n+2)) : ev (primitive ρ hρ c) (t ∘ i.succAbove) x =
      average ρ c (t ∘ i.succAbove) x := ev_of_mem _ _ (meet_le U _ t hx)
  simp only [e,average,Finset.smul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j ∈ ρ.finsupport x, ρ j x • ev c t x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' := hρ j ((ρ.mem_fintsupport_iff x j).mp (ρ.finsupport_subset_fintsupport x hj))
      rw [← inserted_eq c hc t x hx j hj',Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    _ = _ := by rw [← Finset.sum_smul,ρ.sum_finsupport x (Set.mem_univ _),one_smul]

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

theorem cech_vanish (hu : iSup U = ⊤) (z : Hc (scalars E X) U (n+1)) : z = 0 := by
  have cv : (Set.univ : Set X) ⊆ ⋃ i, (U i : Set X) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨pick hu x,pick_mem hu x⟩
  obtain ⟨σ,hs⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ _
    (fun i ↦ (U i).isOpen) cv
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  exact (cl_zero_iff c hc).mpr ⟨primitive σ hs c,d_primitive σ hs c hc⟩

theorem scalar_acyclic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] [FiniteDimensional ℝ E]
    (z : Hs (scalars E X) (n+1)) : z = 0 := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨a,rfl⟩ := (global_bijective (scalars E X) (n+1)).2 z
  obtain ⟨D,b,rfl⟩ := global_rep (scalars E X) (n+1) a
  rw [global_apply,cech_vanish D.total b,map_zero]

end ANNS.ChapterII.SmoothExponentialSequence
