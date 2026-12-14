module

public import ANNS.ChapterI.ProjectiveCharts
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.LinearCombination

/-! # Hausdorff and compact projective spaces for I.7.16

Two projective points have a common affine chart, using separating
continuous linear functionals and a suitable linear combination. Normalizing
nonzero vectors also realizes finite-dimensional projective space as
a continuous image of the compact unit sphere.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology Metric
open scoped LinearAlgebra.Projectivization

namespace ANNS.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Any two projective points lie in a single affine chart. -/
theorem common_chart (p q : ℙ ℂ E) :
    ∃ l : E →L[ℂ] ℂ, p ∈ chartDomain l ∧ q ∈ chartDomain l := by
  obtain ⟨l, _, hl⟩ := exists_dual_vector ℂ p.rep (norm_ne_zero_iff.mpr p.rep_ne_zero)
  have hlp : l p.rep ≠ 0 := by
    rw [hl]
    intro hz
    apply norm_ne_zero_iff.mpr p.rep_ne_zero
    exact congrArg Complex.re hz
  by_cases hlq : l q.rep = 0
  · obtain ⟨m, _, hm⟩ := exists_dual_vector ℂ q.rep (norm_ne_zero_iff.mpr q.rep_ne_zero)
    have hmq : m q.rep ≠ 0 := by
      rw [hm]
      intro hz
      apply norm_ne_zero_iff.mpr q.rep_ne_zero
      exact congrArg Complex.re hz
    by_cases he : l p.rep + m p.rep = 0
    · refine ⟨l + (2 : ℂ) • m, ?_, ?_⟩
      · change l p.rep + 2 * m p.rep ≠ 0
        intro hz
        apply hlp
        linear_combination 2 * he - hz
      · change l q.rep + 2 * m q.rep ≠ 0
        simp [hlq, hmq]
    · refine ⟨l + m, he, ?_⟩
      change l q.rep + m q.rep ≠ 0
      simpa only [hlq, zero_add] using hmq
  · exact ⟨l, hlp, hlq⟩

/-- Hausdorffness is proved for the actual projective quotient topology. -/
@[instance] theorem t2Space : T2Space (ℙ ℂ E) := by
  constructor
  intro p q hpq
  obtain ⟨l, hp, hq⟩ := common_chart p q
  let p' : chartDomain l := ⟨p, hp⟩
  let q' : chartDomain l := ⟨q, hq⟩
  let : T2Space (chartDomain l) := (affineChart l).isEmbedding.t2Space
  have hne : p' ≠ q' := fun h ↦ hpq (congrArg Subtype.val h)
  obtain ⟨U,V,hU,hV,hpU,hqV,hd⟩ := t2_separation hne
  have ho := (isOpen_chartDomain l).isOpenEmbedding_subtypeVal.isOpenMap
  refine ⟨Subtype.val '' U, Subtype.val '' V, ho _ hU, ho _ hV,
    ⟨p', hpU, rfl⟩, ⟨q', hqV, rfl⟩, ?_⟩
  apply Set.disjoint_left.mpr
  rintro z ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  have hvu : v = u := Subtype.ext he
  subst v
  exact Set.disjoint_left.mp hd hu hv

omit [NormedSpace ℂ E] in
theorem sphere_vector_ne_zero (v : sphere (0 : E) 1) : v.val ≠ 0 := by
  intro he
  have h := v.property
  simp [he] at h

/-- The quotient map restricted to the unit sphere. -/
def sphereProjection (v : sphere (0 : E) 1) : ℙ ℂ E :=
  Projectivization.mk ℂ v.val (sphere_vector_ne_zero v)

theorem continuous_sphereProjection : Continuous (sphereProjection (E := E)) :=
  Projectivization.continuous_mk continuous_subtypeVal sphere_vector_ne_zero

theorem sphereProjection_surjective : Surjective (sphereProjection (E := E)) := by
  intro p
  induction p using Projectivization.ind with | h v hv =>
  let w : E := (‖v‖ : ℂ)⁻¹ • v
  have hw : ‖w‖ = 1 := by
    simp [w, norm_smul, norm_ne_zero_iff.mpr hv]
  have hws : w ∈ sphere (0 : E) 1 := by simpa only [mem_sphere_iff_norm, sub_zero] using hw
  refine ⟨⟨w, hws⟩, ?_⟩
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨(‖v‖ : ℂ)⁻¹, rfl⟩

/-- Finite-dimensional complex projective space is compact. -/
@[instance] theorem compactSpace [FiniteDimensional ℂ E] : CompactSpace (ℙ ℂ E) := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  have h := isCompact_range (continuous_sphereProjection (E := E))
  rw [Set.range_eq_univ.mpr (sphereProjection_surjective (E := E))] at h
  exact isCompact_univ_iff.mp h

end ANNS.Projective
