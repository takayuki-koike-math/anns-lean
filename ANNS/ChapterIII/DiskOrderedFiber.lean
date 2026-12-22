module

public import ANNS.ChapterIII.DiskFiniteProjection

/-! # ANNS III.2.88. The diagonal point of a multiple fibre is approached by ordered regular fibres. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
namespace Piece
variable {P : Piece n} {y : P.Base}

abbrev Tuple (P : Piece n) := P.Base × (Fin P.q → H n)

def diagonal (P : Piece n) (x : H n) : P.Tuple := (P.π x,fun _ => x)

def incidence (P : Piece n) : Set P.Tuple := {w | ∀ i, w.2 i ∈ P.fiber w.1}

def bad (P : Piece n) : Set P.Tuple :=
  {w | P.d w.1 = 0} ∪ {w | ¬ Injective w.2}

def value (P : Piece n) (u : H n → ℝ) (w : P.Tuple) := ∑ i, u (w.2 i)

theorem tuple_fst (w : P.Tuple) : AnalyticAt ℂ (@Prod.fst P.Base (Fin P.q → H n)) w :=
  (ContinuousLinearMap.fst ℂ P.Base (Fin P.q → H n)).analyticAt w

theorem tuple_eval (w : P.Tuple) (i : Fin P.q) :
    AnalyticAt ℂ (fun t : P.Tuple => t.2 i) w :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin P.q => H n) i).analyticAt _).comp
    ((ContinuousLinearMap.snd ℂ P.Base (Fin P.q → H n)).analyticAt _)

theorem Single.incidence_germ (hx : P.Single x) :
    AnalyticSetAt P.incidence (P.diagonal x) := by
  apply germ_all
  intro i
  exact germ_inter (AnalyticSetAt.pullback _ (tuple_eval _ i) hx.analytic)
    (germ_eq (hx.projection.comp (tuple_eval _ i)) (tuple_fst _))

theorem Single.bad_germ (hx : P.Single x) :
    AnalyticSetAt P.bad (P.diagonal x) :=
  germ_union (GradientGraph.analytic_zeros ((P.data.analytic _ hx.base).comp (f := @Prod.fst P.Base (Fin P.q → H n)) (tuple_fst (P.diagonal x))))
    (germ_collision (s := fun t : P.Tuple => t.2) (tuple_eval _))

theorem Single.ordered_limit (hx : P.Single x) :
    P.diagonal x ∈ closure (P.incidence \ P.bad) := by
  have h : ∀ y : P.Base, ∃ s : Fin P.q → H n,
      (y ∈ P.regular → Injective s ∧ ∀ i, s i ∈ P.fiber y) ∧
      (y ∉ P.regular → ∀ i, s i = x) := by
    intro y
    by_cases hy : y ∈ P.regular
    · obtain ⟨f,hf,hm⟩ := enumerate hy
      exact ⟨f,fun _ => ⟨hf,hm⟩,fun h => (h hy).elim⟩
    exact ⟨fun _ => x,fun h => (hy h).elim,fun _ _ => rfl⟩
  choose s hs using h
  have ht : Tendsto s (𝓝 (P.π x)) (𝓝 (fun _ => x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_def.mpr
    intro N hN
    filter_upwards [hx.small (eventually_mem_set.mpr hN)] with y hy
    by_cases he : y ∈ P.regular
    · exact hy _ (((hs y).1 he).2 i)
    change s y i ∈ N
    rw [(hs y).2 he i]
    exact mem_of_mem_nhds hN
  have hg : Tendsto (fun y => (y,s y)) (𝓝 (P.π x)) (𝓝 (P.diagonal x)) :=
    tendsto_id.prodMk_nhds ht
  apply mem_closure_iff_frequently.mpr
  intro h'
  obtain ⟨y,hy,hn⟩ := ((P.dense _ hx.base).and_eventually (hg.eventually h')).exists
  obtain ⟨hi,hm⟩ := (hs y).1 hy
  exact hn ⟨hm,fun h => h.elim hy.2 (fun hni => hni hi)⟩

theorem Single.lower (hx : P.Single x) (hu : Tests U u)
    (hi : ∀ᶠ z in 𝓝 x, z ∈ P.Z → z ∈ U)
    (he : ∀ᶠ y in 𝓝 (P.π x), y ∈ P.regular → P.trace u y ≤ c) :
    P.q * u x ≤ c := by
  have hl : P.value u (P.diagonal x) ≤ c := by
    apply test_bound hx.incidence_germ hx.bad_germ hx.ordered_limit
    · intro k b g hg hb hm
      have hf (i : Fin P.q) : AnalyticAt ℂ (fun y => (g y).2 i) b :=
        (tuple_eval (g b) i).comp hg
      apply hu.sum_germ hf
      intro i
      have ht : Tendsto (fun y => (g y).2 i) (𝓝 b) (𝓝 x) := by
        simpa only [hb,diagonal] using (hf i).continuousAt.tendsto
      filter_upwards [ht.eventually hi,hm] with y hy hz
      exact hy (hz i).1
    have h := (tuple_fst (P.diagonal x)).continuousAt.eventually
      ((P.data.base.eventually_mem hx.base).and he)
    filter_upwards [h] with t ht ht' ht''
    have hy : t.1 ∈ P.regular := ⟨ht.1,fun h => ht'' (Or.inl h)⟩
    have hs : Injective t.2 := by_contra fun h => ht'' (Or.inr h)
    exact (trace_of_list (u := u) hy hs ht').symm.trans_le (ht.2 hy)
  simpa [value,diagonal] using hl

end Piece

end ANNS.ChapterIII.DiskExtension

