module

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # ANNS Mini-Exercise I.3.7: Hausdorff distance

We identify the book's infimum over positive neighborhood radii with mathlib's
metric on `NonemptyCompacts`. Thus the existing completeness and compactness
proofs apply to exactly the distance in ANNS. The supremum formula follows the
Appendix, pp. 792–793. For connected limits we use disjoint open neighborhoods
and the Vietoris topology, which mathlib proves agrees with this metric.
-/

@[expose] public section

open Set Metric Filter Topology TopologicalSpace

namespace ANNS.HausdorffCompacts

variable {X : Type*} [MetricSpace X]

/-- The positive radii used in the definition of `dH` in ANNS. -/
def admissibleRadii (A B : NonemptyCompacts X) : Set ℝ :=
  {r | 0 < r ∧ (∀ x ∈ A, infDist x (B : Set X) < r) ∧
    (∀ y ∈ B, infDist y (A : Set X) < r)}

/-- Hausdorff distance with the literal infimum definition in ANNS. -/
noncomputable def neighborhoodDist (A B : NonemptyCompacts X) : ℝ :=
  sInf (admissibleRadii A B)

/-- The directed supremum in Mini-Exercise I.3.7(i). -/
noncomputable def directedSup (A B : NonemptyCompacts X) : ℝ :=
  sSup ((fun x => infDist x (B : Set X)) '' (A : Set X))

theorem finite_hausdorffEDist (A B : NonemptyCompacts X) :
    hausdorffEDist (A : Set X) B ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isCompact.isBounded B.isCompact.isBounded

theorem infDist_le_dist (A B : NonemptyCompacts X) {x : X} (hx : x ∈ A) :
    infDist x (B : Set X) ≤ dist A B :=
  infDist_le_hausdorffDist_of_mem hx (finite_hausdorffEDist A B)

theorem mem_admissibleRadii_of_dist_lt {A B : NonemptyCompacts X} {r : ℝ}
    (hr : dist A B < r) : r ∈ admissibleRadii A B := by
  refine ⟨lt_of_le_of_lt dist_nonneg hr, ?_, ?_⟩
  · exact fun x hx => lt_of_le_of_lt (infDist_le_dist A B hx) hr
  · intro y hy
    exact lt_of_le_of_lt (infDist_le_dist B A hy) (by simpa [dist_comm] using hr)

theorem admissibleRadii_nonempty (A B : NonemptyCompacts X) :
    (admissibleRadii A B).Nonempty :=
  ⟨dist A B + 1, mem_admissibleRadii_of_dist_lt (by linarith)⟩

theorem neighborhoodDist_eq_dist (A B : NonemptyCompacts X) :
    neighborhoodDist A B = dist A B := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    exact csInf_le (show BddBelow (admissibleRadii A B) from ⟨0, fun _ h => h.1.le⟩)
      (mem_admissibleRadii_of_dist_lt hr)
  · apply le_csInf (admissibleRadii_nonempty A B)
    intro r hr
    exact hausdorffDist_le_of_infDist hr.1.le (fun x hx => (hr.2.1 x hx).le)
      (fun y hy => (hr.2.2 y hy).le)

theorem directed_image_bddAbove (A B : NonemptyCompacts X) :
    BddAbove ((fun x => infDist x (B : Set X)) '' (A : Set X)) := by
  refine ⟨dist A B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact infDist_le_dist A B hx

theorem infDist_le_directedSup (A B : NonemptyCompacts X) {x : X} (hx : x ∈ A) :
    infDist x (B : Set X) ≤ directedSup A B :=
  le_csSup (directed_image_bddAbove A B) (mem_image_of_mem _ hx)

theorem directedSup_nonneg (A B : NonemptyCompacts X) : 0 ≤ directedSup A B := by
  obtain ⟨x, hx⟩ := A.nonempty
  exact le_trans infDist_nonneg (infDist_le_directedSup A B hx)

theorem directedSup_le_dist (A B : NonemptyCompacts X) : directedSup A B ≤ dist A B := by
  apply csSup_le (A.nonempty.image _)
  rintro _ ⟨x, hx, rfl⟩
  exact infDist_le_dist A B hx

theorem dist_eq_max_directedSup (A B : NonemptyCompacts X) :
    dist A B = max (directedSup A B) (directedSup B A) := by
  apply le_antisymm
  · apply hausdorffDist_le_of_infDist ((directedSup_nonneg A B).trans (le_max_left _ _))
    · exact fun x hx => (infDist_le_directedSup A B hx).trans (le_max_left _ _)
    · exact fun y hy => (infDist_le_directedSup B A hy).trans (le_max_right _ _)
  · exact max_le (directedSup_le_dist A B) (by simpa [dist_comm] using directedSup_le_dist B A)

/-- Connected compact sets stay connected under Hausdorff limits.
The proof uses the two open sets separating a hypothetical disconnected limit. -/
theorem isConnected_limit {K : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 A)) (hK : ∀ n, IsConnected (K n : Set X)) :
    IsConnected (A : Set X) := by
  refine ⟨A.nonempty, (isPreconnected_iff_subset_of_fully_disjoint_closed A.isCompact.isClosed).mpr ?_⟩
  intro s t hs ht hcover hdisj
  by_contra h
  push Not at h
  obtain ⟨a, ha, has⟩ := Set.not_subset.mp h.1
  obtain ⟨b, hb, hbt⟩ := Set.not_subset.mp h.2
  obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ := normal_separation hs ht hdisj
  have hAU : ((A : Set X) ∩ U).Nonempty :=
    ⟨b, hb, hsU ((hcover hb).resolve_right hbt)⟩
  have hAV : ((A : Set X) ∩ V).Nonempty :=
    ⟨a, ha, htV ((hcover ha).resolve_left has)⟩
  have hAcov : (A : Set X) ⊆ U ∪ V := fun x hx =>
    (hcover hx).imp (fun hx => hsU hx) (fun hx => htV hx)
  have hecov := hlim.eventually
    ((NonemptyCompacts.isOpen_subsets_of_isOpen (hU.union hV)).mem_nhds hAcov)
  have heU := hlim.eventually
    ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).mem_nhds hAU)
  have heV := hlim.eventually
    ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hV).mem_nhds hAV)
  obtain ⟨n, hncov, hnU, hnV⟩ := (hecov.and (heU.and heV)).exists
  obtain ⟨x, _, hxU, hxV⟩ := (hK n).2 U V hU hV hncov hnU hnV
  exact Set.disjoint_left.mp hUV hxU hxV

end ANNS.HausdorffCompacts

namespace ANNS.ChapterI

open HausdorffCompacts

variable {X : Type*} [MetricSpace X]

/-- ANNS Mini-Exercise I.3.7(i), for the book's literal infimum definition. -/
theorem mini_exercise_3_7_i (A B : NonemptyCompacts X) :
    neighborhoodDist A B = max (directedSup A B) (directedSup B A) := by
  rw [neighborhoodDist_eq_dist, dist_eq_max_directedSup]

/-- ANNS Mini-Exercise I.3.7(ii): all metric axioms for the book's distance. -/
theorem mini_exercise_3_7_ii (A B C : NonemptyCompacts X) :
    0 ≤ neighborhoodDist A B ∧
    (neighborhoodDist A B = 0 ↔ A = B) ∧
    neighborhoodDist A B = neighborhoodDist B A ∧
    neighborhoodDist A C ≤ neighborhoodDist A B + neighborhoodDist B C := by
  simp only [neighborhoodDist_eq_dist]
  exact ⟨dist_nonneg, dist_eq_zero, dist_comm A B, dist_triangle A B C⟩

/-- ANNS Mini-Exercise I.3.7(iii). -/
theorem mini_exercise_3_7_iii {K : ℕ → NonemptyCompacts X} {A : NonemptyCompacts X}
    (hlim : Tendsto K atTop (𝓝 A)) (hK : ∀ n, IsConnected (K n : Set X)) :
    IsConnected (A : Set X) := isConnected_limit hlim hK

/-- ANNS Mini-Exercise I.3.7(iv). -/
theorem mini_exercise_3_7_iv [CompleteSpace X] : CompleteSpace (NonemptyCompacts X) :=
  inferInstance

/-- ANNS Mini-Exercise I.3.7(v). -/
theorem mini_exercise_3_7_v (hX : TotallyBounded (univ : Set X)) :
    TotallyBounded (univ : Set (NonemptyCompacts X)) := by
  simpa using NonemptyCompacts.totallyBounded_subsets_of_totallyBounded hX

/-- ANNS Mini-Exercise I.3.7(vi). -/
theorem mini_exercise_3_7_vi [CompactSpace X] : CompactSpace (NonemptyCompacts X) :=
  inferInstance

end ANNS.ChapterI
