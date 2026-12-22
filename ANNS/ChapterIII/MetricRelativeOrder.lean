module

public import ANNS.ChapterIII.KodairaEigen
public import ANNS.ChapterIII.ContinuousLineSpectrum

/-! # ANNS III.2.113. Relative eigenvalues detect arbitrary real lower bounds and their stability. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Filter Set Function Atlas HolBundle HolBundle.Presentation Bundle
open Plurisubharmonic Plurisubharmonic.Representation Plurisubharmonic.Mollifier
open MeasureTheory _root_.Metric
open scoped Topology Manifold ContDiff Classical ComplexOrder ComplexConjugate

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {L : Presentation A V 1}
    {x y : X} {n : ℕ}
open HolBundle.Presentation.Hodge
open OneOne Bidegree.FiberHodge KodairaEmbedding Hypersurface Levi
open scoped Matrix
variable {m : ℕ} {G R S : OneOne.Mat n} {c d : ℝ}

/-- The converse to the coframe criterion in III.2.136. -/
theorem eigen_lower (hg : G.PosDef) (hr : R.IsHermitian) (h : Lower G R c) (i : Fin n) :
    -c ≤ eigen hg hr i := by
  let q := increasingFrame hg hr
  have heq : q.γ = eigen hg hr := increasing_values hg hr
  have he := (Sylvester.posSemidef_pull _ q.nonsingular).mpr h
  have hb : pull (R + (c : ℂ) • G) q.B = pull R q.B + (c : ℂ) • pull G q.B := by
    simp only [pull,Matrix.transpose_add,Matrix.transpose_smul,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul]
  rw [hb,q.unit,q.spectrum] at he
  have hh := (Complex.nonneg_iff.mp (he.diag_nonneg (i := i))).1
  simp [Bidegree.FiberHodge.diag,heq] at hh
  linarith

theorem order_eigen_iff (hg : G.PosDef) (hr : R.IsHermitian) (c : ℝ) :
    (R - (c : ℂ) • G).PosSemidef ↔ ∀ i, c ≤ eigen hg hr i := by
  have h : (R - (c : ℂ) • G).PosSemidef ↔ Lower G R (-c) := by
    simp only [Lower,Complex.ofReal_neg,neg_smul,sub_eq_add_neg]
  rw [h]
  constructor
  · exact fun h i => by simpa using eigen_lower hg hr h i
  exact fun h => lower_of_eigen hg hr (by simpa using h)

theorem order_weaken (hg : G.PosDef) (hr : R.IsHermitian)
    (h : (R - (c : ℂ) • G).PosSemidef) (hd : d ≤ c) :
    (R - (d : ℂ) • G).PosSemidef :=
  (order_eigen_iff hg hr d).mpr fun i => hd.trans ((order_eigen_iff hg hr c).mp h i)

theorem some_lower (hg : G.PosDef) (hr : R.IsHermitian) :
    ∃ C : ℝ, (R - (C : ℂ) • G).PosSemidef := by
  obtain ⟨c,hc⟩ := (Set.finite_range (eigen hg hr)).bddBelow
  exact ⟨c,(order_eigen_iff hg hr c).mpr (fun i => hc (mem_range_self i))⟩

theorem stable_order {Y : Type} [TopologicalSpace Y] {f g : Y → OneOne.Mat n}
    (hg : Continuous g) (hf : Continuous f)
    (hp : ∀ y, (g y).PosDef) (hh : ∀ y, (f y).IsHermitian) {x : Y}
    (hb : (f x - (c : ℂ) • g x).PosSemidef) (hd : d < c) :
    ∀ᶠ y in 𝓝 x, (f y - (d : ℂ) • g y).PosSemidef := by
  have h := (order_eigen_iff (hp x) (hh x) c).mp hb
  have h' : ∀ᶠ y in 𝓝 x, ∀ i, d ≤ eigen (hp y) (hh y) i := by
    apply eventually_all.mpr
    intro i
    exact ((continuous_eigen hg hf hp hh i).continuousAt.eventually
      (lt_mem_nhds (hd.trans_le (h i)))).mono (fun _ he => le_of_lt he)
  exact h'.mono fun y hy => (order_eigen_iff (hp y) (hh y) _).mpr hy

theorem stable_on {Y : Type} [TopologicalSpace Y] {f g : Y → OneOne.Mat n}
    {S : Set Y} (ho : IsOpen S) (hg : ContinuousOn g S) (hf : ContinuousOn f S)
    (hp : ∀ y ∈ S, (g y).PosDef) (hh : ∀ y ∈ S, (f y).IsHermitian) {x : Y}
    (hx : x ∈ S) (hb : (f x - (c : ℂ) • g x).PosSemidef) (hd : d < c) :
    ∀ᶠ y in 𝓝 x, (f y - (d : ℂ) • g y).PosSemidef := by
  have h := stable_order (x := (⟨x,hx⟩ : S)) (continuousOn_iff_continuous_domRestrict.mp hg)
    (continuousOn_iff_continuous_domRestrict.mp hf) (fun y => hp y y.property)
    (fun y => hh y y.property) hb hd
  have hm : ∀ᶠ y in Filter.map (Subtype.val : S → Y) (𝓝 ⟨x,hx⟩),
      (f y - (d : ℂ) • g y).PosSemidef := eventually_map.mpr h
  rw [map_nhds_subtypeVal] at hm
  exact hm.filter_mono (by rw [ho.nhdsWithin_eq hx])

end ANNS.ChapterIII.MetricRegularization

