module

public import ANNS.ChapterIII.MetricCombinedOrder

/-! # ANNS III.2.113. A single continuous lower bound for every term, including on the singular set. -/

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

theorem meets_mono (x : X) (hh : Meets g h x c) (hd : d ≤ c) : Meets g h x d :=
  (meets_iff g h x _).mpr fun i => hd.trans ((meets_iff g h x _).mp hh i)

theorem continuous_minorant [T2Space X] [ParacompactSpace X]
    (f : ℕ → L.Metric) (hh : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j, Meets g (f j) y C) :
    ∃ w : X → ℝ, Continuous w ∧ ∀ x j, Meets g (f j) x (w x) := by
  let T := fun x => {t : ℝ | ∀ j, Meets g (f j) x t}
  have hT (x) : Convex ℝ (T x) := by
    have he : T x = ⋂ j, ⋂ i, Iic (eigenvalue g (f j) x i) := by
      ext t
      simp only [T,mem_ofPred_eq,meets_iff,mem_iInter,mem_Iic]
    rw [he]
    exact convex_iInter (fun _ => convex_iInter fun _ => convex_Iic _)
  obtain ⟨w,hw⟩ := exists_continuous_forall_mem_convex_of_local_const hT hh
  exact ⟨w,w.continuous,hw⟩

namespace Assembly

variable {s : L.SingularMetric} (a : Assembly s)

/-- At a fixed center only finitely many closures meet. Use the same
lower bound for their negative penalty jets on a neighborhood. -/
theorem jets_near (u : L.Display) (hu : x ∈ u.base) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ i ∈ a.indices y, (a.minusJet i u (u.e y) -
      (C : ℂ) • (u.baseMetric g).m (u.e y)).PosSemidef := by
  choose c hc using fun i => a.jet_bound g i u hu
  let I := {i | x ∈ closure (a.U i)}
  have hf : I.Finite := a.locally.closure.point_finite x
  obtain ⟨C,hC⟩ := (hf.image c).bddBelow
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ I, (a.minusJet i u (u.e y) -
      (c i : ℂ) • (u.baseMetric g).m (u.e y)).PosSemidef :=
    (eventually_all_finite hf).mpr fun i _ => hc i
  refine ⟨C,?_⟩
  filter_upwards [he,a.locally.closure.eventually_subset (fun _ => isClosed_closure) x,
    u.base.isOpen.eventually_mem hu] with y hy hs hy'
  intro i hi
  have hi' : i ∈ I := hs (subset_closure (a.mem_indices.mp hi))
  exact order_weaken ((u.baseMetric g).pos _ (u.to_domain hy'))
    (a.jet_hermitian i u _ (u.to_domain hy')) (hy i hi') (hC (mem_image_of_mem c hi'))

theorem lower_near (hp : s.Semipositive) (x : X) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ j, Meets g (a.metrics j) y C := by
  obtain ⟨u,hu⟩ := L.displays_cover x
  obtain ⟨C,hC⟩ := a.jets_near g u hu
  refine ⟨C,?_⟩
  filter_upwards [hC,u.base.isOpen.eventually_mem hu] with y hy hy'
  exact fun j => a.combined_bound g u hy' (a.full_list y j)
    (fun i hi => a.inFrame_bound g i u hp hi hy' (hy i hi) j)

theorem deficit_bound [T2Space X] [SigmaCompactSpace X] (hp : s.Semipositive)
    (hc : Continuous ε) :
    ∃ W : X → ℝ, Continuous W ∧ ∀ j x, deficit g (a.metrics j) ε x ≤ W x := by
  let := b.charted
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (H n) X
  obtain ⟨w,hw,hb⟩ := continuous_minorant g a.metrics (a.lower_near g hp)
  refine ⟨fun x => max 0 (ε x - w x),continuous_const.max (hc.sub hw),?_⟩
  intro j x
  apply (deficit_le g (a.metrics j) ε x (le_max_left _ _)).mpr
  exact meets_mono g _ x (hb x j) (by linarith [le_max_right (0:ℝ) (ε x - w x)])

end Assembly

end ANNS.ChapterIII.MetricRegularization

