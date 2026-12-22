module

public import ANNS.ChapterIII.BumpCompactControl

/-! # ANNS III.2.181. Density on the overlap and control at exterior points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
attribute [local instance] localCompact
variable [LocallyCompactSpace X] [SecondCountableTopology X]
variable (p : Atlas A)

/-- A single sequence converges on every compact of the overlap while
    keeping all prescribed exterior errors below the given tolerance. -/
theorem Approximates.sequence (b : Approximates A U V) (t : space p U)
    (d : D.Finite) (j : D ⊆ V) (i : Disjoint (U : Set X) D)
    (g : X → ℂ) (hr : 0 < r) :
    ∃ s : ℕ → space p V, Tendsto (fun n => restrict p b.le (s n)) atTop (𝓝 t) ∧
      ∀ n, ∀ x ∈ D, ‖extend (s n).val x - g x‖ ≤ r := by
  let C := CompactExhaustion.choice ↥U
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have pos (n : ℕ) : 0 < min (ε n) r := lt_min (by unfold ε; positivity) hr
  choose w h k e using fun n => b.near (holomorphic p t)
    ((C.isCompact n).image continuous_subtypeVal) (fun _ hx => by
      obtain ⟨x,_,rfl⟩ := hx
      exact x.property) d j i g (pos n)
  refine ⟨fun n => realize p (h n),?_,fun n x hx => ?_⟩
  · apply tendsto_subtype_rng.mpr
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K u
    obtain ⟨m,l⟩ := C.exists_superset_of_isCompact u
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    have z : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [z.eventually (gt_mem_nhds hδ),eventually_ge_atTop m] with n hn en
    intro x hx
    have a := k n x.val (mem_image_of_mem _ (C.subset en (l hx)))
    rw [extend_val] at a
    rw [dist_comm,dist_eq_norm]
    exact a.trans_lt (lt_of_le_of_lt (min_le_left _ _) hn)
  change ‖extend (realize p (h n)).val x - g x‖ ≤ r
  rw [realize_val p _ (j hx)]
  exact (e n x hx).trans (min_le_right _ _)

theorem Approximates.dense (b : Approximates A U V) : DenseRange (restrict p b.le) := by
  intro f
  obtain ⟨s,l,_⟩ := b.sequence p f (finite_empty) (empty_subset _) (disjoint_empty _) (fun _ => 0)
    (show (0 : ℝ) < 1 from zero_lt_one)
  exact mem_closure_of_tendsto l (Eventually.of_forall fun n => ⟨s n,rfl⟩)

theorem Approximates.dense_difference (b : Approximates A (U ⊓ V) V) :
    DenseRange (difference p U V) := by
  intro f
  refine closure_minimal ?_ isClosed_closure (b.dense p f)
  rintro _ ⟨s,rfl⟩
  exact subset_closure (show ∃ t, difference p U V t = restrict p b.le s from
    ⟨(0,-s),by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      change (0 : ℂ) - -s.val (Set.inclusion b.le x) = s.val (Set.inclusion b.le x)
      rw [zero_sub,neg_neg]⟩)

end ANNS.ChapterIII.Bumping.Runge

