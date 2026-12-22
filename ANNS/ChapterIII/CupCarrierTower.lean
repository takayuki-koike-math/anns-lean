module

public import ANNS.ChapterIII.CupAcyclicCarrier
public import ANNS.ChapterIII.CupLocalSimplexBasis
public import ANNS.ChapterIII.CupEuclideanRetract

/-! # Uniform carriers from an ambient retraction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Simplicial
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open ANNS.SmallSingular (singular)
variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p q n : ℕ}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence AnalyticGeometry HodgeVolume ChernData
open Matrix
attribute [local instance] OrderedCech.has_ext


open LocalChains
namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space M] [CompactSpace M] {b : A.Pure n} (R : SmoothRetract b E)

omit [T2Space M] in
/-- Metric balls of a uniform radius retract into prescribed open neighborhoods. -/
theorem uniform_ret {W : M → Set M} (ho : ∀ x, IsOpen (W x)) (hw : ∀ x,x ∈ W x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : M, ∃ y : M,
      Metric.ball (R.emb x) δ ⊆ R.domain ∩ R.ret ⁻¹' W y := by
  let U : M → Set E := fun y => R.domain ∩ R.ret ⁻¹' W y
  have hu (y : M) : IsOpen (U y) :=
    R.continuousOn_ret.isOpen_inter_preimage R.isOpen (ho y)
  have hm : range R.emb ⊆ ⋃ y,U y := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,R.mem x,by rw [mem_preimage,R.left x]; exact hw x⟩
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range R.continuous_emb) hu hm
  exact ⟨δ,hδ,fun x => h _ ⟨x,rfl⟩⟩

theorem uniform_vanish (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : M, ∃ U : Set M, (∀ q, Vanish A U q) ∧
      (∀ y, dist (R.emb y) (R.emb x) < δ → y ∈ U) ∧
      (∀ y ∈ U, dist (R.emb y) (R.emb x) < r) := by
  have h (x : M) : ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ (∀ q, Vanish A W q) ∧
      ∀ y ∈ W, dist (R.emb y) (R.emb x) < r/2 := by
    obtain ⟨a,ha⟩ := (line A).displays_cover x
    let c := a.cut ⟨R.emb ⁻¹' Metric.ball (R.emb x) (r/2),
      Metric.isOpen_ball.preimage R.continuous_emb⟩
    have hx : x ∈ c.base := ⟨ha,Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨W,C,hx,ho,hi,_,hc,hv⟩ := LocalSimplexBasis.chart_ball c x hx
    exact ⟨W,ho,hx,convex_vanish c (hi.trans hc) hv,fun _ hy => (hc (hi hy)).2⟩
  choose W ho hw hv hd using h
  obtain ⟨δ,hδ,H⟩ := R.uniform_ret ho hw
  refine ⟨δ,hδ,fun x => ?_⟩
  obtain ⟨i,hi⟩ := H x
  have hi' (y : M) (hy : dist (R.emb y) (R.emb x) < δ) : y ∈ W i :=
    (R.left y) ▸ (show R.ret (R.emb y) ∈ W i from (hi hy).2)
  refine ⟨W i,hv i,hi',fun y hy => ?_⟩
  have h₁ := hd i y hy
  have h₂ := hd i x (hi' x (by simpa using hδ))
  exact lt_of_le_of_lt (dist_triangle_right _ _ (R.emb i)) (by linarith)

/-- Uniformly nested carriers. The radius required by all levels depends only
on the embedding and on the finite degree through which the chain is lifted. -/
theorem tower (p : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ (δ : ℝ) (W : ℕ → M → Set M), 0 < δ ∧
      (∀ q ≤ p, ∀ x : M, Vanish A (W q x) q ∧
        (∀ y, dist (R.emb y) (R.emb x) < δ → y ∈ W q x) ∧
        ∀ y ∈ W q x, dist (R.emb y) (R.emb x) < r) ∧
      ∀ q, q+1 ≤ p → ∀ x y, dist (R.emb x) (R.emb y) < δ → W q x ⊆ W (q+1) y := by
  induction p generalizing r with
  | zero =>
    obtain ⟨δ,hδ,H⟩ := R.uniform_vanish r hr
    choose U hv hm hs using H
    exact ⟨δ,fun _ => U,hδ,fun q _ x => ⟨hv x q,hm x,hs x⟩,fun q h => by omega⟩
  | succ p ih =>
    obtain ⟨a,ha,H⟩ := R.uniform_vanish r hr
    choose U hv hm hs using H
    let t := min (a/2) r
    obtain ⟨b,V,hb,hV,hf⟩ := ih t (lt_min (half_pos ha) hr)
    refine ⟨min t b,fun q => if q ≤ p then V q else U,
      lt_min (lt_min (half_pos ha) hr) hb,?_,?_⟩
    · intro q hq x
      dsimp
      split
      · rename_i h
        obtain ⟨e,i,j⟩ := hV q h x
        exact ⟨e,fun y hy => i y (lt_min_iff.mp hy).2,
          fun y hy => (lt_min_iff.mp (j y hy)).2⟩
      · exact ⟨hv x q,fun y hy => hm x y
          (((lt_min_iff.mp (lt_min_iff.mp hy).1).1).trans (half_lt_self ha)),hs x⟩
    · intro q hq x y hxy
      dsimp only
      rw [ite_eq_left (show q ≤ p by omega)]
      by_cases e : q+1 ≤ p
      · rw [ite_eq_left e]
        exact hf q e x y (lt_min_iff.mp hxy).2
      rw [ite_eq_right e]
      intro z hz
      apply hm
      have h₁ := (lt_min_iff.mp ((hV q (by omega) x).2.2 z hz)).1
      have h₂ := (lt_min_iff.mp (lt_min_iff.mp hxy).1).1
      exact lt_of_le_of_lt (dist_triangle _ (R.emb x) _) (by linarith)

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
