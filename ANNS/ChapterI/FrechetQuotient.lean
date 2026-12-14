module

public import ANNS.Foundations
public import ANNS.ChapterI.FrechetConstructions

/-! # Quotients of Fréchet spaces, ANNS I.6.42(iii)

The quotient seminorm is the infimum over representatives. Finite maxima
are taken BEFORE passing to the quotient, as in the Appendix. Their open
balls are exactly the images of the original seminorm balls. Completeness
uses mathlib's theorem for complete first-countable additive groups.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology NNReal

namespace ANNS.Frechet

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The infimum seminorm on the actual algebraic quotient. -/
def quotientSeminorm (p : Seminorm ℂ E) (S : Submodule ℂ E) : Seminorm ℂ (E ⧸ S) := by
  letI := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace ℂ E := { norm_smul_le := fun c x ↦ (map_smul_eq_mul p c x).le }
  exact normSeminorm ℂ (E ⧸ S)

theorem quotientSeminorm_mk_le (p : Seminorm ℂ E) (S : Submodule ℂ E) (x : E) :
    quotientSeminorm p S (S.mkQ x) ≤ p x := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact Submodule.Quotient.norm_mk_le S x

/-- Representatives approximate the infimum to any positive precision. -/
theorem quotientSeminorm_approx (p : Seminorm ℂ E) (S : Submodule ℂ E)
    (y : E ⧸ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E, S.mkQ x = y ∧ p x < quotientSeminorm p S y + ε := by
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact Submodule.Quotient.norm_mk_lt y hε

theorem quotientSeminorm_mono {p q : Seminorm ℂ E} (h : p ≤ q) (S : Submodule ℂ E) :
    quotientSeminorm p S ≤ quotientSeminorm q S := by
  intro y
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x, rfl, hx⟩ := quotientSeminorm_approx q S y hε
  exact ((quotientSeminorm_mk_le p S x).trans (h x)).trans hx.le

/-- The exact image-of-balls equality from Appendix I.6.42(iii). -/
theorem quotientSeminorm_ball (p : Seminorm ℂ E) (S : Submodule ℂ E) (r : ℝ) :
    S.mkQ '' p.ball 0 r = (quotientSeminorm p S).ball 0 r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Seminorm.mem_ball_zero] at hx ⊢
    exact (quotientSeminorm_mk_le p S x).trans_lt hx
  · intro hy
    have hlt : quotientSeminorm p S y < r := (Seminorm.mem_ball_zero _).mp hy
    obtain ⟨x, hx, hb⟩ := quotientSeminorm_approx p S y (sub_pos.mpr hlt)
    refine ⟨x, ?_, hx⟩
    rw [Seminorm.mem_ball_zero]
    linarith

/-- All finite maxima, quotiented after the maximum is formed. -/
def quotientSeminorms {ι : Type*} (p : ι → Seminorm ℂ E) (S : Submodule ℂ E)
    (s : Finset ι) : Seminorm ℂ (E ⧸ S) := quotientSeminorm (s.sup p) S

theorem quotientSeminorms_mono {ι : Type*} (p : ι → Seminorm ℂ E) (S : Submodule ℂ E)
    {s t : Finset ι} (hst : s ⊆ t) : quotientSeminorms p S s ≤ quotientSeminorms p S t :=
  quotientSeminorm_mono (Finset.sup_mono hst) S

section Topology
variable [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem quotientSeminorm_continuous {p : Seminorm ℂ E} (hp : Continuous p)
    (S : Submodule ℂ E) : Continuous (quotientSeminorm p S) := by
  apply S.isOpenQuotientMap_mkQ.isQuotientMap.continuous_iff.mpr
  change Continuous ((quotientSeminorm p S).comp S.mkQ)
  apply Seminorm.continuous_of_le hp
  intro x
  exact quotientSeminorm_mk_le p S x

/-- These seminorms induce precisely the quotient topology, even for a nonclosed subspace. -/
theorem quotient_withSeminorms {ι : Type*} {p : ι → Seminorm ℂ E}
    (hp : WithSeminorms p) (S : Submodule ℂ E) : WithSeminorms (quotientSeminorms p S) := by
  classical
  apply SeminormFamily.withSeminorms_of_hasBasis
  have hmap := hp.hasBasis_zero_ball.map S.mkQ
  rw [S.isOpenQuotientMap_mkQ.map_nhds_eq, map_zero] at hmap
  refine hmap.to_hasBasis ?_ ?_
  · rintro ⟨s, r⟩ hr
    refine ⟨(quotientSeminorms p S s).ball 0 r,
      SeminormFamily.basisSets_singleton_mem _ s hr, ?_⟩
    exact (quotientSeminorm_ball (s.sup p) S r).symm.subset
  · intro V hV
    obtain ⟨t, r, hr, rfl⟩ := (SeminormFamily.basisSets_iff _).mp hV
    let s := t.biUnion id
    refine ⟨(s, r), hr, ?_⟩
    rw [quotientSeminorm_ball]
    apply Seminorm.ball_antitone
    apply Finset.sup_le
    intro a ha
    exact quotientSeminorms_mono p S (Finset.subset_biUnion_of_mem id ha)

end Topology

/-- The increasing sequence of quotient seminorms used verbatim in the Appendix. -/
def increasingQuotientSeminorms (p : ℕ → Seminorm ℂ E) (S : Submodule ℂ E) (j : ℕ) :
    Seminorm ℂ (E ⧸ S) := quotientSeminorms p S (Finset.range (j + 1))

theorem increasingQuotientSeminorms_monotone (p : ℕ → Seminorm ℂ E) (S : Submodule ℂ E) :
    Monotone (increasingQuotientSeminorms p S) := by
  intro i j hij
  exact quotientSeminorms_mono p S (Finset.range_mono (Nat.add_le_add_right hij 1))

/-- The exact natural-number-indexed Appendix family generates the quotient topology. -/
theorem quotient_withIncreasingSeminorms [TopologicalSpace E] [IsTopologicalAddGroup E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p) (S : Submodule ℂ E) :
    WithSeminorms (increasingQuotientSeminorms p S) := by
  classical
  apply (quotient_withSeminorms hp S).congr
  · intro j
    refine ⟨{Finset.range (j + 1)}, 1, ?_⟩
    simp only [Finset.sup_singleton, one_smul]
    exact le_rfl
  · intro s
    refine ⟨{s.sup id}, 1, ?_⟩
    simp only [Finset.sup_singleton, one_smul]
    exact quotientSeminorms_mono p S (fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))

/-- The compatible additive uniformity on a quotient. -/
@[instance_reducible]
def quotientUniformity [TopologicalSpace E] [IsTopologicalAddGroup E] (S : Submodule ℂ E) :
    UniformSpace (E ⧸ S) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ S)

/-- I.6.42(iii): closed quotients are Fréchet, with explicit countable defining seminorms. -/
theorem closed_quotient [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
    {p : ℕ → Seminorm ℂ E} (hp : WithSeminorms p)
    (S : Submodule ℂ E) (hS : IsClosed (S : Set E)) :
    WithSeminorms (quotientSeminorms p S) ∧ T2Space (E ⧸ S) ∧
      FirstCountableTopology (E ⧸ S) ∧
      @CompleteSpace (E ⧸ S) (quotientUniformity S) := by
  let : FirstCountableTopology E := hp.firstCountableTopology
  let := hS
  have hq := quotient_withSeminorms hp S
  exact ⟨hq, inferInstance, hq.firstCountableTopology,
    QuotientAddGroup.completeSpace_right E S.toAddSubgroup⟩

end ANNS.Frechet
