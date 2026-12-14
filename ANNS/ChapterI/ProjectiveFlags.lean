module

public import ANNS.ChapterI.ProjectivePrefix

/-! # The partition by the last nonzero homogeneous coordinate -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

variable {N : ℕ}

/-- Coordinate flag: all homogeneous coordinates strictly after k vanish. -/
def flag (k : Fin N) : Set (ℙ ℂ (Fin N → ℂ)) := {p | ∀ i, k < i → p.rep i = 0}

/-- The open cell in its flag: coordinate k is nonzero, and later ones vanish. -/
def stratum (k : Fin N) : Set (ℙ ℂ (Fin N → ℂ)) :=
  {p | p.rep k ≠ 0 ∧ p ∈ flag k}

theorem rep_coordinate_zero_iff (v : Fin N → ℂ) (hv : v ≠ 0) (i : Fin N) :
    (Projectivization.mk ℂ v hv).rep i = 0 ↔ v i = 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← hc]
  simp [Units.smul_def, Pi.smul_apply, c.ne_zero]

@[simp] theorem mem_flag_mk (k : Fin N) (v : Fin N → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ flag k ↔ ∀ i, k < i → v i = 0 := by
  simp only [flag, mem_ofPred_eq, rep_coordinate_zero_iff]

@[simp] theorem mem_stratum_mk (k : Fin N) (v : Fin N → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ stratum k ↔ v k ≠ 0 ∧ ∀ i, k < i → v i = 0 := by
  change (_ ≠ 0 ∧ _) ↔ _
  simp only [ne_eq, rep_coordinate_zero_iff, mem_flag_mk]

theorem projectivePrefix_mem_flag (k : Fin N) (p : ℙ ℂ ((Fin k.val → ℂ) × ℂ)) :
    projectivePrefix k p ∈ flag k := by
  induction p using Projectivization.ind with | h v hv =>
  apply (mem_flag_mk k _ _).mpr
  exact prefixMap_after k v

theorem projectivePrefix_mem_stratum_iff (k : Fin N) (p : ℙ ℂ ((Fin k.val → ℂ) × ℂ)) :
    projectivePrefix k p ∈ stratum k ↔ p ∈ chartDomain (ContinuousLinearMap.snd ℂ _ ℂ) := by
  induction p using Projectivization.ind with | h v hv =>
  change Projectivization.mk ℂ (prefixMap k v) _ ∈ stratum k ↔ _
  rw [mem_stratum_mk, mem_chartDomain_mk, prefixMap_last]
  exact and_iff_left (prefixMap_after k v)

/-- The coordinate flag is the actual closed projective image of the prefix space. -/
theorem range_projectivePrefix (k : Fin N) : range (projectivePrefix k) = flag k := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact projectivePrefix_mem_flag k q
  · intro hp
    let a := prefixCoordinates k p.rep
    have he : prefixMap k a = p.rep := prefixMap_coordinates k p.rep hp
    have ha : a ≠ 0 := by
      intro hz
      apply p.rep_ne_zero
      rw [← he, hz, map_zero]
    refine ⟨Projectivization.mk ℂ a ha, ?_⟩
    change Projectivization.mk ℂ (prefixMap k a) _ = p
    exact (congrArg (Projectivization.mk' ℂ) (Subtype.ext he)).trans p.mk_rep

theorem isClosed_flag (k : Fin N) : IsClosed (flag k) := by
  rw [← range_projectivePrefix]
  exact (projectivePrefix_isClosedEmbedding k).isClosed_range

/-- The image of the affine chart in the prefix is precisely its open stratum. -/
theorem image_projectivePrefix_chart (k : Fin N) :
    projectivePrefix k '' chartDomain (ContinuousLinearMap.snd ℂ (Fin k.val → ℂ) ℂ) = stratum k := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (projectivePrefix_mem_stratum_iff k q).mpr hq
  · intro hp
    obtain ⟨q,rfl⟩ := (range_projectivePrefix k).symm ▸ hp.2
    exact ⟨q,(projectivePrefix_mem_stratum_iff k q).mp hp,rfl⟩

/-- Different last nonzero homogeneous coordinates give disjoint cells. -/
theorem strata_disjoint (k j : Fin N) (hkj : k ≠ j) : Disjoint (stratum k) (stratum j) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  rcases lt_or_gt_of_ne hkj with h | h
  · exact hq.1 (hp.2 j h)
  · exact hp.1 (hq.2 k h)

/-- Every nonzero homogeneous vector has a last nonzero coordinate. -/
theorem exists_stratum (p : ℙ ℂ (Fin N → ℂ)) : ∃ k : Fin N, p ∈ stratum k := by
  classical
  have hv : ∃ i, p.rep i ≠ 0 := by
    by_contra h
    push Not at h
    exact p.rep_ne_zero (funext h)
  let s : Finset (Fin N) := Finset.univ.filter (fun i ↦ p.rep i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := hv
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let k := s.max' hs
  refine ⟨k,(Finset.mem_filter.mp (Finset.max'_mem s hs)).2,?_⟩
  intro i hki
  by_contra hi
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact (not_le.mpr hki) (Finset.le_max' s i his)

theorem iUnion_stratum : (⋃ k : Fin N, stratum k) = univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  exact exists_stratum p

/-- A point of a flag with its last coordinate zero belongs to an earlier cell. -/
theorem exists_earlier_stratum (k : Fin N) (p : ℙ ℂ (Fin N → ℂ))
    (hp : p ∈ flag k) (hk : p.rep k = 0) : ∃ j : Fin N, j < k ∧ p ∈ stratum j := by
  obtain ⟨j,hj⟩ := exists_stratum p
  refine ⟨j,?_,hj⟩
  rcases lt_trichotomy j k with h | h | h
  · exact h
  · subst j
    exact (hj.1 hk).elim
  · exact (hj.1 (hp j h)).elim

end ANNS.Projective
