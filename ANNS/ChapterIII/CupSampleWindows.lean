module

public import ANNS.ChapterIII.CupNerveTransport
public import ANNS.ChapterIII.CupSample
public import ANNS.ChapterIII.CupRetractSimplexSmall

/-! # Realizing the open nearest-site windows -/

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


open OrderedCarrier TopParameters
namespace SmoothRetract
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {b : A.Pure n} (R : SmoothRetract b E)
    {δ t : ℝ} (B : Sample (range R.emb) (2*n) δ t)

def windows (i : B.P) : Opens M :=
  ⟨R.emb ⁻¹' (Set.ofPred fun z => B.Active z i.val),(B.open_active i.val).preimage R.continuous_emb⟩

theorem windows_cover : iSup (R.windows B) = ⊤ := by
  apply top_unique
  intro x _
  exact Opens.mem_iSup.mpr (B.active_cover _ ⟨x,rfl⟩)

def points (v : Fin (p+1) → B.P) (j : Fin (p+1)) : E := B.f (v j).val

theorem windows_small {r : ℝ} (ht : 4*t ≤ r) : R.SmallDiameter r (R.windows B) := by
  intro i x hx y hy
  have ex : B.Active (R.emb x) i.val := hx
  have ey : B.Active (R.emb y) i.val := hy
  exact lt_of_le_of_lt (dist_triangle_left _ _ (B.f i.val)) (by linarith [ex.2.1,ey.2.1])

def everyGood : Prop :=
  ∀ (q : ℕ) (v : Fin (q+1) → B.P), Common (R.windows B) v → R.Good (R.points B v)

def realizeSample (h : R.everyGood B) : Realizer A (R.windows B) where
  obj v hv := R.simplexOf (R.points B v) (h _ v hv)
  face v hv i := R.simplexOf_face (h _ v hv) i

theorem uniform_realizer [CompactSpace M] (r : ℝ) (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ {δ t : ℝ} (B : Sample (range R.emb) (2*n) δ t),
      2*t < η → ∃ h : R.everyGood B, R.NearLabels r (R.realizeSample B h) := by
  obtain ⟨ρ,hρ,hg⟩ := R.uniform_good
  let W : M → Set M := fun x => R.emb ⁻¹' Metric.ball (R.emb x) (r/2)
  obtain ⟨u,hu,hw⟩ := R.uniform_ret (W:=W)
    (fun _ => Metric.isOpen_ball.preimage R.continuous_emb)
    (fun _ => Metric.mem_ball_self (half_pos hr))
  refine ⟨min ρ u,lt_min hρ hu,?_⟩
  intro δ t B ht
  have hh : R.everyGood B := by
    rintro q v ⟨x,hx⟩
    apply hg (R.emb x) ⟨x,rfl⟩
    intro i
    have he : B.Active (R.emb x) (v i).val := hx i
    exact he.2.1.trans (lt_min_iff.mp ht).1
  refine ⟨hh,?_⟩
  intro q v hv x hx z
  obtain ⟨y,hy⟩ := hw x
  have hxy : R.ret (R.emb x) ∈ W y := (hy (Metric.mem_ball_self hu)).2
  rw [R.left x] at hxy
  have hz : blend (R.points B v) (fromStandard q z.down).val ∈ Metric.ball (R.emb x) u := by
    apply blend_mem_ball _ (fromStandard q z.down).property
    intro i
    have he : B.Active (R.emb x) (v i).val := hx i
    exact he.2.1.trans (lt_min_iff.mp ht).2
  have hzy : ((R.realizeSample B hh).obj v hv).val.down.hom z ∈ W y := (hy hz).2
  have distW {u : M} (hu : u ∈ W y) : dist (R.emb u) (R.emb y) < r/2 := hu
  exact lt_of_le_of_lt (dist_triangle_right _ _ (R.emb y)) (by linarith [distW hxy,distW hzy])

end SmoothRetract

end ANNS.ChapterIII.IntersectionCup
