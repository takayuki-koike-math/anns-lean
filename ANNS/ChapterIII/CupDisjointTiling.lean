module

public import ANNS.ChapterIII.CupPositiveTiling

/-! # Identifying every coefficient of a disjoint realization -/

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


open ChartedSubdivision LocalChains TopParameters
namespace TopParameters
variable {T : Type} [Fintype T] {s : T → ModelSpace p → M} {o : T → ℤ}

variable [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {b : A.Pure n} (g : Fundamental.Metric b)
    (h : ∀ i, Signed A (s i) (o i)) (hu : ∀ i, o i = 1 ∨ o i = -1)
    (hi : ∀ i, InjOn (s i) (simplex p))
    (hd : Pairwise fun i j => Disjoint (s i '' interior (simplex p))
      (s j '' interior (simplex p))) (w : T → ℤ)

include hu hi hd in
theorem weight_eq_one (hn : ∀ x : M,NormalAt g x (signedSum h w)) (i : T) : w i = 1 := by
  obtain ⟨U,ho,⟨x,hx⟩,hsub,e⟩ := exists_open_dichotomy s
    (fun j => (h j).continuous) (fun j => (h j).interior_open)
    (h i).interior_open ((GeometricIteration.simplex_inside p).image (s i))
  have hm := count_eq_one g h hu hi w ho hx e (hn x)
  rw [countAt,Finset.sum_eq_single i] at hm
  · rwa [ite_eq_left (image_mono interior_subset (hsub hx))] at hm
  · intro j _ hj
    apply ite_eq_right
    intro m
    rcases e j with q|q
    · exact Set.disjoint_left.mp (hd hj) (q hx) (hsub hx)
    · exact Set.disjoint_left.mp q hx m
  · simp

omit [MeasurableSpace M] [BorelSpace M] in
/-- If embedded oriented simplices have disjoint interiors, it suffices to
carry the integral orientation class. No signs or coverage are stipulated for
the chain produced by the carrier argument. -/
theorem triangulable_of_carried (b : A.Pure n)
    {s : T → ModelSpace (2*n) → M} (h : ∀ i, Signed A (s i) (o i))
    (hu : ∀ i, o i = 1 ∨ o i = -1) (hi : ∀ i, InjOn (s i) (simplex (2*n)))
    (hd : Pairwise fun i j => Disjoint (s i '' interior (simplex (2*n)))
      (s j '' interior (simplex (2*n))))
    (c : T → ℤ) (v : C A (2*n+1))
    (hv : d (2*n) v = (integralCycle b).z - chain (fun i => simplexOf (h i)) c) :
    Triangulable A (2*n) := by
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  let w : T → ℤ := fun i => c i * o i
  have hw : signedSum h w = (integralCycle b).z - d (2*n) v := by
    rw [hv,sub_sub_cancel,signedSum]
    congr 1
    funext i
    change c i * o i * o i = c i
    rcases hu i with hi|hi <;> rw [hi] <;> ring
  have hc : NoBoundary (signedSum h w) := by
    intro k e
    rw [hw,map_sub,(integralCycle b).closed k e,closed_d v k e,sub_zero]
  have he (α : ScalarForm A) : Hodge.integral g α = periodEv (2*n) α (signedSum h w) := by
    rw [hw,map_sub,period_d b rfl,sub_zero]
    exact (integralCycle b).integral g α
  have ha : ∀ x : M,NormalAt g x (signedSum h w) :=
    fun _ => ⟨univ,isOpen_univ,trivial,fun α _ => he α⟩
  have hp (i : T) : 0 < w i := by rw [weight_eq_one g h hu hi hd w ha]; exact one_pos
  intro I B hB
  exact triangulable_of_positive b h hu hi w hp hc
    ((integral_iff_locallyPositive g hc).mp he) B hB

end TopParameters

end ANNS.ChapterIII.IntersectionCup
