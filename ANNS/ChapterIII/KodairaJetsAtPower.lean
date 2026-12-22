module

public import ANNS.ChapterIII.KodairaApproximation

/-! # ANNS III.2.136. Uniform conditions for prescribing values and first jets -/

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


structure Interpolates (M : HolBundle.Object A 1) : Prop where
  pair : ∀ {x y : X} {U T : Opens X}, x ≠ y → ∀ (e : M.data.Frame T) (f : M.data.Frame U)
      (hx : x ∈ T) (hy : y ∈ U),Function.Surjective
        (fun t : sec M.sheaf ⊤ => (value M e hx t,value M f hy t))
  jet : ∀ {x : X} {T : Opens X} (e : M.data.Frame T) (hx : x ∈ T),
    Function.Surjective (fun t : sec M.sheaf ⊤ =>
      Ideal.Quotient.mk (maximal A x ^ 2) (coefficient M e hx t 0))

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem add_pole {l j : ℕ} (c : Center A x l)
    (h : LogPole c j u) (hv : ContinuousAt v x) : LogPole c j (u+v) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨w+v,hw.add hv,?_⟩
  filter_upwards [he] with y hy
  rw [Pi.add_apply,hy,Pi.add_apply,add_assoc]

variable [T2Space X] (L : HolBundle.Object A 1) (h : L.data.Metric)
    (hp : h.IsPositive) (k : (inverseCanonical b).data.Metric)

theorem approximation_bound (a : Approximates (curvatureMetric h hp b) D u)
    (h₁ : ∀ x, Lower (centralCurvature h b x) (centralCurvature k b x) C)
    (hm : C + D + 1 ≤ (m : ℝ)) :
    ∀ j, SmoothCurvatureLower (curvatureMetric h hp b)
      (LineWeights.shift (twistedPower L h b k m) (a.smooth j)) (fun _ => 1) :=
  fun j => shifted_twist_lower L h b hp k (a.smooth j) h₁ (a.lower j) hm

theorem jets_at_power (hpole : HasPoles (curvatureMetric h hp b) 1 D)
    (h₁ : ∀ x, Lower (centralCurvature h b x) (centralCurvature k b x) C)
    (hm : C + D + 1 ≤ (m : ℝ))
    (e : (HolBundle.Line.power L m).data.Frame T) (hx : x ∈ T) :
    Function.Surjective (fun t : sec (HolBundle.Line.power L m).sheaf ⊤ =>
      Ideal.Quotient.mk (maximal A x ^ 2) (coefficient (HolBundle.Line.power L m) e hx t 0)) := by
  obtain ⟨l,c,w,hw,hc,⟨a⟩⟩ := hpole x
  let M := HolBundle.Line.power L m
  exact jet_of_poles _ M _ (adjointIso b M) (curvatureMetric_kahler h hp b)
    (a.increases _ (twistedPower L h b k m)) (approximation_bound L h hp k a h₁ hm) c e hx hc hw
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
