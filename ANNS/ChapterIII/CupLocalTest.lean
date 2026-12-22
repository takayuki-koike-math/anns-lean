module

public import ANNS.ChapterIII.CupCoarseComparison
public import ANNS.ChapterIII.ConstantHarmonicUnit
public import ANNS.ChapterIII.SerreIntrinsicIntegral
public import ANNS.ChapterIII.SmoothL2Definite

/-! # Local test forms and finite decompositions for top periods -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 6000

open CategoryTheory Set Function Filter TopologicalSpace MeasureTheory
open scoped ContDiff Classical Topology Manifold Simplicial ComplexOrder
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup
open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms CurrentDR CurrentDR.Pairing
open Hodge HodgeVolume

variable {M : TopCat.{0}} {A : Atlas M} {Y : SSet.{0}} {p n : ℕ}

theorem Diagram.periods_local_sum (D : Diagram A Y) (c : D.Charted) (p : ℕ)
    {J : Type} [Fintype J] {α : ScalarForm A} {β : J → ScalarForm A}
    (he : ∀ a : (line A).Display, read a α = ∑ j,read a (β j)) :
    D.periods p α = ∑ j,D.periods p (β j) := by
  funext s
  obtain ⟨a,ha⟩ := c s
  have h := (D.smooth s).display a ha
  rw [Finset.sum_apply]
  simp_rw [D.periods_eq s ⟨a,le_top⟩ ha]
  change localIntegral _ (read a α) = ∑ j,localIntegral _ (read a (β j))
  rw [he]
  let L : Local a.domain →+ ℂ := {
    toFun := localIntegral (a.e ∘ D.param s)
    map_zero' := by simpa only [sub_self] using localIntegral_sub h 0 0
    map_add' := localIntegral_add h }
  exact map_sum L _ _

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)

/-- A finite decomposition subordinate to the supplied cover. -/
theorem exists_local_pieces (α : ScalarForm A) {I : Type} (U : I → Set M)
    (hu : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i,U i) :
    ∃ (J : Type) (_ : Fintype J) (l : J → I) (β : J → ScalarForm A),
      (∀ j,Carried (β j) (U (l j))) ∧
      (∀ a : (line A).Display, read a α = ∑ j,read a (β j)) ∧
      Hodge.integral g α = ∑ j,Hodge.integral g (β j) := by
  let := b.charted
  let := b.real ∞
  obtain ⟨Q⟩ := CompactSmoothPartition.exists_of_isCompact (E := H n) isCompact_univ hu hc
  let f : Q.Index → M → ℂ := fun i y => Q.weight i y
  have hf (i) : (line A).SmoothOn ⊤ (f i) := smooth_weight _ b (Q.weight i).contMDiff
  have he (y : M) : ∑ i, f i y = 1 := by
    simp only [f,← Complex.ofReal_sum,Q.sum_eq_one y (mem_univ y),Complex.ofReal_one]
  have hs (i) : Carried (Hodge.scale α (hf i)) (tsupport (Q.weight i)) :=
    scale_carried _ _ (fun y hy => by simp [f,image_eq_zero_of_notMem_tsupport hy])
  refine ⟨Q.Index,inferInstance,Q.chart,fun i => Hodge.scale α (hf i),?_,?_,?_⟩
  · exact fun i a z hz ht => hs i a z hz (fun h => ht (Q.subordinate i h))
  · intro a
    apply Bidegree.evaluate_ext
    intro z hz
    rw [map_sum]
    simp only [CurrentDR.Pairing.read]
    simp_rw [scale_apply α _ _ hz]
    rw [← Finset.sum_smul,he,one_smul]
  · have ha : Carried α univ := fun _ _ _ h => (h trivial).elim
    unfold Hodge.integral
    simp_rw [sum_density g α ha hf (fun y _ => he y)]
    exact integral_finsetSum _ fun i _ => Carried.integrable g (hs i) (Q.compact i)

/-- Local agreement on a cover suffices to compare a chain with integration. -/
theorem Diagram.integral_of_local (D : Diagram A Y) (c : D.Charted)
    (z : Chain Y p) {I : Type} (U : I → Set M)
    (hu : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i,U i)
    (h : ∀ i (α : ScalarForm A), Carried α (U i) →
      Hodge.integral g α = valueAt ℂ z (D.periods p α)) (α : ScalarForm A) :
    Hodge.integral g α = valueAt ℂ z (D.periods p α) := by
  obtain ⟨J,_,l,β,hβ,he,hi⟩ := exists_local_pieces g α U hu hc
  rw [hi,D.periods_local_sum c p he,map_sum]
  exact Finset.sum_congr rfl fun j _ => h (l j) (β j) (hβ j)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem local_test_positive (h : (line A).Metric) (x : M) :
    0 < point g h (DeRham.unit A) (DeRham.unit A) x := by
  obtain ⟨a,ha⟩ := (line A).displays_cover x
  let d := standard a
  have hx : x ∈ d.base := ha
  let u : (line A).Inside ⊤ := ⟨d,le_top⟩
  rw [point_chart g h _ _ u hx]
  apply point_pos
  intro e
  have hv := (line A).sectionKernel_eval (DeRham.scalarOne A) d hx
    (show x ∈ (⊤ : Opens M) from trivial) 0
  rw [Form.point_eq _ d le_top hx] at hv
  have hz := (congrFun e 0).symm.trans hv
  change (0 : Alg a.dim) = ((line A).localFrame ()).read x (1 : H 1) 0 • (1 : Alg a.dim) at hz
  rw [(line A).read_localFrame (i := ()) (show x ∈ (line A).U () from trivial),
    ProductBundle.read] at hz
  exact one_ne_zero (α := ℂ) (by simpa [constantPart_one] using (congrArg (constantPart a.dim) hz.symm))

/-- Every nonempty open set carries a scalar test of nonzero integral. -/
theorem exists_local_test (U : Set M) (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ α : ScalarForm A, Carried α U ∧ Hodge.integral g α ≠ 0 := by
  obtain ⟨x,hx⟩ := hn
  let := b.charted
  let := b.real ∞
  obtain ⟨Q,hq⟩ := partition_nonnegative (E := H n)
    (U := fun _ : Unit => U) (isCompact_singleton (x := x))
    (fun _ => hu) (singleton_subset_iff.mpr (mem_iUnion.mpr ⟨(),hx⟩))
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((Q.sum_eq_one x (mem_singleton x)).trans_ne one_ne_zero)
  let h := (line A).metric_exists.some
  let v := DeRham.unit A
  let w := h.pair (starE g (line A) ⊤ v) v
  have hs := smooth_weight (line A) b (Q.weight i).contMDiff
  let α := Hodge.scale w hs
  have off (y : M) (hy : y ∉ U) : (Q.weight i y : ℂ) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hy' => hy (Q.subordinate i hy')),Complex.ofReal_zero]
  have ha : Carried α U := scale_carried _ _ off
  refine ⟨α,ha,?_⟩
  have he (y : M) : (value g α y).re = Q.weight i y * (point g h v v y).re := by
    obtain ⟨a,hy⟩ := Hodge.inside (line A) (U := ⊤) (show y ∈ (⊤ : Opens M) from trivial)
    change (value g (Hodge.scale w hs) y).re = Q.weight i y * (value g w y).re
    rw [value_eq g _ a hy,value_eq g _ a hy,localDensity,localDensity,quotient,quotient,
      scale_apply _ _ _ (a.val.to_domain hy),a.val.e.left_inv (a.val.source hy),map_smul,
      smul_eq_mul,mul_div_assoc,Complex.re_ofReal_mul]
  have hi' : Integrable (value g α) (dV g) :=
    Carried.integrable g (show Carried α univ from fun _ _ _ hh => (hh trivial).elim) isCompact_univ
  have hp : 0 < (Hodge.integral g α).re := by
    have hr : (∫ y,(value g α y).re ∂dV g) = (Hodge.integral g α).re := integral_re hi'
    rw [← hr]
    apply integral_pos_of_integrable_nonneg_ne_zero (x:=x)
      (Complex.continuous_re.comp (value_continuous g α)) hi'.re
    · intro y
      rw [Function.comp_apply,he]
      exact mul_nonneg (hq i y) (Complex.nonneg_iff.mp (point_ge g h v y)).1
    · rw [Function.comp_apply,he]
      exact mul_ne_zero hi (Complex.pos_iff.mp (local_test_positive g h x)).1.ne'
  exact fun e => hp.ne' (congrArg Complex.re e)

end ANNS.ChapterIII.IntersectionCup
