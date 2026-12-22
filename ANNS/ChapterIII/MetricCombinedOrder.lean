module

public import ANNS.ChapterIII.MetricPartOrder

/-! # ANNS III.2.113. The smooth maximum transfers curvature to the intrinsic line bundle inequality. -/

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
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : L.Metric) {ε : X → ℝ}
open Plurisubharmonic.Chain
variable {k : ℕ}

theorem meets_of_frame (u : L.Display) (hu : x ∈ u.base)
    (hl : (Strict.matrix (h.weight u ∘ u.e.symm) (u.e x) -
      (c : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef) :
    Meets g h x c := by
  let z : u.domain := ⟨_,u.to_domain hu⟩
  have hb : (curvatureMatrix h u z - (c : ℂ) • (u.baseMetric g).m z).PosSemidef := by
    rw [curvature_levi]
    exact hl
  have ha := (order_eigen_iff ((u.baseMetric g).pos z z.property)
    (curvature_hermitian h u z) c).mp hb
  apply (meets_iff g h x c).mpr
  intro v
  have he := eigenvalue_chart g h u z v
  rw [show u.e.symm z = x from u.e.left_inv (u.source hu)] at he
  rw [he]
  exact ha _

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)

theorem combined_bound (u : L.Display) (hu : x ∈ u.base)
    {j : ℕ} {t : Finset (WeightChart L)} (ht : a.LocalList x j t)
    (hl : ∀ i ∈ t, (Strict.matrix (a.inFrame i u j) (u.e x) -
      (c : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef) :
    Meets g (a.metrics j) x c := by
  let F := fun z i => a.inFrame i u j z
  have he : (a.metrics j).weight u ∘ u.e.symm =ᶠ[𝓝 (u.e x)]
      fun z => finSoft t j (F z) := by
    have hn : Tendsto u.e.symm (𝓝 (u.e x)) (𝓝 x) := by
      simpa only [u.e.left_inv (u.source hu)] using
        (u.e.continuousAt_symm (u.e.map_source (u.source hu))).tendsto
    exact hn.eventually (a.local_weight ht u hu)
  apply meets_of_frame g _ u hu
  unfold Strict.matrix
  rw [PotentialCurrent.same_hessian he]
  exact finSoft_matrix (G := F) ht.nonempty j
    (fun i hi => (a.inFrame_smooth i u (ht.sub hi) hu j).of_le (by simp)) hl

theorem meets_tail (hc : Continuous ε) (hs : SingularLower g s ε) (hx : a.Regular x)
    (hd : d < ε x) : ∀ᶠ j in atTop, Meets g (a.metrics j) x d := by
  obtain ⟨u,hu⟩ := L.displays_cover x
  have he : ∀ᶠ j in atTop, ∀ i ∈ a.free x,
      (Strict.matrix (a.inFrame i u j) (u.e x) -
        (d : ℂ) • (u.baseMetric g).m (u.e x)).PosSemidef :=
    (eventually_all_finite (a.free x).finite_toSet).mpr fun i hi =>
      a.inFrame_tail g i u hc hs hi hu hd
  filter_upwards [he,a.free_list hx] with j hj ht
  exact a.combined_bound g u hu ht hj

theorem deficit_limit (hc : Continuous ε) (hs : SingularLower g s ε) (hx : a.Regular x) :
    Tendsto (fun j => deficit g (a.metrics j) ε x) atTop (𝓝 0) :=
  deficit_zero g x fun _ ht => a.meets_tail g hc hs hx (sub_lt_self _ ht)

end Assembly

end ANNS.ChapterIII.MetricRegularization
