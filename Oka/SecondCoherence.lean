module

public import Oka.IdealGeneration

/-! Oka's second coherence theorem for the full vanishing ideal of a closed
analytic subset of a finite-dimensional complex manifold. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.AnalyticSheaf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]


/-- A section belongs to the ideal exactly when all its values on Z are zero. -/
theorem mem_ideal_iff (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) :
    (∃ t : IdealSection (E := E) D Z U, idealInclusion D Z U t = s) ↔
      ∀ p : U, p.val ∈ Z → sectionValue p s = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact (restriction_eq_zero_iff D Z U _).mp (idealInclusion_vanishes D Z U t)
  · intro h
    exact exists_idealSection D Z U s ((restriction_eq_zero_iff D Z U s).mpr h)

/-- Membership in the kernel is invariant under taking positive powers. -/
theorem restriction_pow_eq_zero_iff (D : Opens X) (Z : Set D) (U : Opens D)
    (s : Section (E := E) D univ U) {m : ℕ} (hm : 0 < m) :
    toSubset D Z U (s ^ m) = 0 ↔ toSubset D Z U s = 0 := by
  rw [restriction_eq_zero_iff, restriction_eq_zero_iff]
  refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
  · have he : sectionValue p (s ^ m) = 0 := h p hp
    rw [map_pow] at he
    exact eq_zero_of_pow_eq_zero he
  · change sectionValue p (s ^ m) = 0
    rw [map_pow, show sectionValue p s = 0 from h p hp, zero_pow hm.ne']

variable [FiniteDimensional ℂ E]

/-- Oka II. The equations are arbitrary local presentations. In particular no
assumption about generators of the vanishing ideal at singular points is needed. -/
theorem idealSheaf_coherent [IsManifold 𝓘(ℂ, E) ∞ X] (D : Opens X) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := E) D Z) :
    Coherent (structureSheaf (E := E) D) (idealSheaf D Z) :=
  coherent_of_mono _ (kernel.ι (restrictionMorphism D Z))
    (ideal_isFiniteType D Z hclosed hZ) (manifold_structureSheaf_coherent D)

/-- The second coherence theorem on any open subset of ℂⁿ, including n = 0. -/
theorem oka_second (n : ℕ) (D : Opens (Fin n → ℂ)) (Z : Set D)
    (hclosed : IsClosed Z) (hZ : LocallyAnalytic (E := Fin n → ℂ) D Z) :
    Coherent (structureSheaf (E := Fin n → ℂ) D) (idealSheaf D Z) :=
  idealSheaf_coherent D Z hclosed hZ

/-- When there are local equations at every point of D, relative closedness
follows. Here the input is stated entirely with analytic germs. -/
theorem coherent_ideal_of_local_equations (D : Opens E) (Z : Set D)
    (h : ∀ p : D, Second.AnalyticSetAt (ambientSubset D Z) p.val) :
    Coherent (structureSheaf (E := E) D) (idealSheaf D Z) := by
  apply idealSheaf_coherent
  · apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨n, f, hf, he⟩ := h p
    have hn : ¬ ∀ i, f i p.val = 0 :=
      fun h0 => hp ((ambient_mem D Z p).mp (he.self_of_nhds.mpr h0))
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have ht : Tendsto (Subtype.val : D → E) (𝓝 p) (𝓝 p.val) :=
      continuous_subtypeVal.continuousAt
    change ∀ᶠ q in 𝓝 p, q ∉ Z
    filter_upwards [ht.eventually he, ht.eventually ((hf i).continuousAt.eventually_ne hi)]
      with q hq hne
    exact fun hqZ => hne ((hq.mp ((ambient_mem D Z q).mpr hqZ)) i)
  · intro p _
    obtain ⟨n, f, hf, he⟩ := h p
    have ha := Filter.eventually_all.mpr (fun i => (hf i).eventually_analyticAt)
    obtain ⟨U, hs, hU, hpU⟩ := mem_nhds_iff.mp
      (ha.and (he.and (show ∀ᶠ x in 𝓝 p.val, x ∈ D from D.isOpen.mem_nhds p.property)))
    refine ⟨U, hU, hpU, fun x hx => (hs hx).2.2, n, f, ?_, ?_⟩
    · exact fun i => (holomorphic_iff_analytic hU).mpr (fun x hx => (hs hx).1 i)
    · exact fun q hq => (ambient_mem D Z q).symm.trans (hs hq).2.1

/-- Convenience form for a common zero set given by a finite family on D.
Relative closedness follows from continuity. -/
theorem coherent_ideal_of_equations (D : Opens E) {ι : Type} [Fintype ι]
    (f : ι → E → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) D) :
    Coherent (structureSheaf (E := E) D)
      (idealSheaf D {x : D | ∀ i, f i x.val = 0}) := by
  apply idealSheaf_coherent
  · rw [show {x : D | ∀ i, f i x.val = 0} = ⋂ i, {x : D | f i x.val = 0} by ext; simp]
    exact isClosed_iInter (fun i =>
      isClosed_eq (hf i).continuousOn.domRestrict continuous_const)
  · intro p _
    let e := Fintype.equivFin ι
    refine ⟨D, D.isOpen, p.property, subset_rfl, _, fun j => f (e.symm j),
      fun j => (holomorphic_iff_analytic D.isOpen).mpr (hf _), ?_⟩
    intro q _
    exact ⟨fun h j => h _, fun h i => by simpa using h (e i)⟩

end Oka.AnalyticSheaf
