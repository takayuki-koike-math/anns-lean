module

public import ANNS.ChapterIII.KodairaJetsAtPower

/-! # ANNS III.2.136. A common exponent for both maps of (191) from uniform pole families -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open MeasureTheory HodgeVolume PointBlowup Multiplier
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {b : A.Pure n} {g : Fundamental.Metric b} {u v : X → ℝ}


variable [T2Space X] (L : HolBundle.Object A 1) (h : L.data.Metric)
    (hp : h.IsPositive) (k : (inverseCanonical b).data.Metric)

theorem pairs_at_power (hpole : HasPoles (curvatureMetric h hp b) 0 D)
    (h₁ : ∀ x, Lower (centralCurvature h b x) (centralCurvature k b x) C)
    (hm : C + (D + D) + 1 ≤ (m : ℝ)) {y : X} (hne : x ≠ y)
    (e : (HolBundle.Line.power L m).data.Frame T) (f : (HolBundle.Line.power L m).data.Frame U)
    (hx : x ∈ T) (hy : y ∈ U) :
    Function.Surjective (fun t : sec (HolBundle.Line.power L m).sheaf ⊤ =>
      (value (HolBundle.Line.power L m) e hx t,value (HolBundle.Line.power L m) f hy t)) := by
  obtain ⟨l,c,w,hw,hc,⟨a⟩⟩ := hpole x
  obtain ⟨r,d,z,hz,hd,⟨a'⟩⟩ := hpole y
  let M := HolBundle.Line.power L m
  have hc' : ∀ t ∉ ({x,y} : Set X),ContinuousAt (w+z) t :=
    fun t ht => (hc t (fun h => ht (Or.inl h))).add (hd t (fun h => ht (Or.inr h)))
  have hp' : LogPole d 0 (w+z) := by
    rw [add_comm]
    exact add_pole d hz (hc y hne.symm)
  exact pair_of_poles _ M _ (adjointIso b M) (curvatureMetric_kahler h hp b)
    ((a.add a').increases _ (twistedPower L h b k m))
    (approximation_bound L h hp k (a.add a') h₁ hm) hne c d e f hx hy hc'
    (add_pole c hw (hd x hne)) hp'

theorem interpolation_of_poles (b : A.Pure n)
    (h₀ : ∃ D,HasPoles (curvatureMetric h hp b) 0 D)
    (h₁ : ∃ D,HasPoles (curvatureMetric h hp b) 1 D) :
    ∃ m₀ : ℕ,∀ m ≥ m₀,Interpolates (HolBundle.Line.power L m) := by
  let k := (inverseCanonical b).data.metric_exists.some
  obtain ⟨C,_,hc⟩ := curvature_bound (inverseCanonical b) k (curvatureMetric h hp b)
  obtain ⟨D,hd⟩ := h₀
  obtain ⟨E,he⟩ := h₁
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (C + max (D+D) E + 1)
  refine ⟨m₀,fun m hm => ?_⟩
  have hu := hm₀.le.trans (Nat.cast_le.mpr hm)
  exact ⟨fun hne e f hx hy => pairs_at_power L h hp k hd hc
    (by linarith [le_max_left (D+D) E]) hne e f hx hy,
    fun e hx => jets_at_power L h hp k he hc (by linarith [le_max_right (D+D) E]) e hx⟩
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
