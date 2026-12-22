module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Bases
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # ANNS III.3.30. Two-sided dense orbits from an exterior factor

The dynamics on the boundary is a homeomorphism.  The map from the external
circle to the boundary need only be a measurable factor almost everywhere.
The proof uses nonsingular ergodicity and positivity on open sets.
-/

@[expose] public section

open Set TopologicalSpace Filter MeasureTheory

namespace ANNS.ChapterIII.Dynamics.Perez

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)

/-- Points with dense two-sided orbit for the boundary homeomorphism. -/
def denseOrbits : Set X := {x | DenseRange fun n : ℤ => (T ^ n) x}

/-- Points whose two-sided orbit visits a given set. -/
def hits (U : Set X) : Set X := ⋃ n : ℤ, (T ^ n) ⁻¹' U

theorem mem_hits {x : X} {U : Set X} : x ∈ hits T U ↔ ∃ n : ℤ, (T ^ n) x ∈ U := by
  simp only [hits, mem_iUnion, mem_preimage]

theorem subset_hits (U : Set X) : U ⊆ hits T U := by
  intro x hx
  exact (mem_hits T).2 ⟨0, by simpa using hx⟩

theorem hits_open {U : Set X} (hU : IsOpen U) : IsOpen (hits T U) :=
  isOpen_iUnion fun n : ℤ => hU.preimage (T ^ n).continuous

theorem hits_invariant (U : Set X) : T ⁻¹' hits T U = hits T U := by
  have step (n : ℤ) (x : X) : (T ^ n) (T x) = (T ^ (n + 1)) x := by
    rw [zpow_add, zpow_one, Homeomorph.mul_apply]
  ext x
  rw [mem_preimage, mem_hits, mem_hits]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rwa [← step]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n - 1, by rwa [step, sub_add_cancel]⟩

theorem denseOrbits_eq {B : Set (Set X)} (hb : IsTopologicalBasis B) (h0 : ∅ ∉ B) :
    denseOrbits T = ⋂ U : B, hits T U.val := by
  ext x
  change Dense (range fun n : ℤ => (T ^ n) x) ↔ _
  rw [hb.dense_iff, mem_iInter]
  constructor
  · intro h U
    have hn : U.val.Nonempty := Set.ne_empty_iff_nonempty.mp fun e => h0 (e ▸ U.property)
    obtain ⟨_, hu, n, rfl⟩ := h U.val U.property hn
    exact (mem_hits T).2 ⟨n, hu⟩
  · intro h U hU _
    obtain ⟨n, hn⟩ := (mem_hits T).1 (h ⟨U, hU⟩)
    exact ⟨_, hn, n, rfl⟩

theorem denseOrbits_isGδ [SecondCountableTopology X] : IsGδ (denseOrbits T) := by
  obtain ⟨B, hc, h0, hb⟩ := exists_countable_basis X
  let : Countable B := hc.to_subtype
  rw [denseOrbits_eq T hb h0]
  exact IsGδ.iInter_of_isOpen fun U => hits_open T (hb.isOpen U.property)

variable [MeasurableSpace X] [OpensMeasurableSpace X]
variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → Y} {p : Y → X}

/-- The inverse image of an invariant open set is almost invariant on the
source.  A single almost-everywhere semiconjugacy relation suffices. -/
theorem ae_mem_invariant (hg : PreErgodic g ν) (hp : AEMeasurable p ν)
    (he : ∀ᵐ y ∂ν, p (g y) = T (p y)) {V : Set X} (hv : IsOpen V)
    (hfix : T ⁻¹' V = V) (hpos : ν.map p V ≠ 0) :
    ∀ᵐ x ∂ν.map p, x ∈ V := by
  have hi : g ⁻¹' (p ⁻¹' V) =ᵐ[ν] p ⁻¹' V := by
    filter_upwards [he] with y hy
    change (p (g y) ∈ V) ↔ (p y ∈ V)
    rw [hy]
    change (p y ∈ T ⁻¹' V) ↔ _
    rw [hfix]
  rw [Measure.map_apply_of_aemeasurable hp hv.measurableSet] at hpos
  have hz := (hg.measure_self_or_compl_eq_zero
    (hp.nullMeasurableSet_preimage hv.measurableSet) hi).resolve_left hpos
  rw [ae_iff]
  change ν.map p Vᶜ = 0
  rw [Measure.map_apply_of_aemeasurable hp hv.measurableSet.compl]
  exact hz

/-- Each nonempty open set is visited by almost every two-sided orbit when
the pushforward gives positive measure to every nonempty open set. -/
theorem ae_hits [Measure.IsOpenPosMeasure (ν.map p)] (hg : PreErgodic g ν)
    (hp : AEMeasurable p ν) (he : ∀ᵐ y ∂ν, p (g y) = T (p y))
    {U : Set X} (hu : IsOpen U) (hne : U.Nonempty) :
    ∀ᵐ x ∂ν.map p, x ∈ hits T U :=
  ae_mem_invariant T hg hp he (hits_open T hu) (hits_invariant T U)
    ((hits_open T hu).measure_ne_zero _ (hne.mono (subset_hits T U)))

variable [SecondCountableTopology X]

theorem denseOrbits_ae [Measure.IsOpenPosMeasure (ν.map p)] (hg : PreErgodic g ν)
    (hp : AEMeasurable p ν) (he : ∀ᵐ y ∂ν, p (g y) = T (p y)) :
    ∀ᵐ x ∂ν.map p, x ∈ denseOrbits T := by
  obtain ⟨B, hc, h0, hb⟩ := exists_countable_basis X
  let : Countable B := hc.to_subtype
  rw [denseOrbits_eq T hb h0]
  simp only [mem_iInter, ae_all_iff]
  intro U
  exact ae_hits T hg hp he (hb.isOpen U.property)
    (Set.ne_empty_iff_nonempty.mp fun e => h0 (e ▸ U.property))

/-- The topological and measure-theoretic conclusion of III.3.30, given a
full-support boundary factor of a nonsingular ergodic source. -/
theorem denseOrbits_of_factor [IsProbabilityMeasure ν] [Measure.IsOpenPosMeasure (ν.map p)]
    (hg : PreErgodic g ν) (hp : AEMeasurable p ν)
    (he : ∀ᵐ y ∂ν, p (g y) = T (p y)) :
    Dense (denseOrbits T) ∧ IsGδ (denseOrbits T) ∧ ν.map p (denseOrbits T) = 1 := by
  have ha := denseOrbits_ae T hg hp he
  refine ⟨Measure.dense_of_ae ha, denseOrbits_isGδ T, ?_⟩
  have heq : denseOrbits T =ᵐ[ν.map p] (univ : Set X) := by
    filter_upwards [ha] with x hx
    exact iff_of_true hx (mem_univ x)
  rw [measure_congr heq, Measure.map_apply_of_aemeasurable hp MeasurableSet.univ,
    preimage_univ, measure_univ]

end ANNS.ChapterIII.Dynamics.Perez
