module

public import ANNS.ChapterIII.KodairaNadel

/-! # ANNS III.2.136. Applying III.2.135 to one or two logarithmic poles -/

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


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open PointBlowup Multiplier
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]
    {b : A.Pure n} (g : Fundamental.Metric b)
    (M F : HolBundle.Object A 1) (eF : Tangent.omegaWith b n F ≅ M.sheaf)
    {σ : F.data.SingularMetric} {a : ℕ → F.data.Metric}
    (hg : g.Kahler) (ha : IncreasesTo g a σ)
    (hk : ∀ j,SmoothCurvatureLower g (a j) (fun _ => 1))


omit [T2Space X] in
theorem support_of_continuous {S : Set X} (h : ∀ y ∉ S,ContinuousAt σ.correction y) :
    (σ.multiplier g).support ⊆ S := by
  intro y hy
  by_contra hn
  exact hy (chart_ideal_top g (h y hn) (σ.admissible g) (EventuallyEq.rfl))

omit [T2Space X] in
theorem pole_ideal {l j : ℕ} (c : Center A x l) (h : LogPole c j σ.correction) :
    (σ.multiplier g).atPoint x = maximal A x ^ (j+1) :=
  log_stalk c g (σ.admissible g) h

include hg ha hk eF in
theorem jet_of_poles {l : ℕ} (c : Center A x l)
    (e : M.data.Frame T) (hx : x ∈ T) (h : ∀ z ≠ x,ContinuousAt σ.correction z)
    (hp : LogPole c 1 σ.correction) :
    Function.Surjective (fun t : sec M.sheaf ⊤ =>
      Ideal.Quotient.mk (maximal A x ^ 2) (coefficient M e hx t 0)) :=
  formula_191_jet (σ.multiplier g) M e hx (support_of_continuous g F h)
    (pole_ideal g F c hp) (nadel_one g M F eF hg ha hk)

include hg ha hk eF in
theorem pair_of_poles {l k : ℕ} {y : X} (hne : x ≠ y) (c : Center A x l) (d : Center A y k)
    (e : M.data.Frame T) (f : M.data.Frame U) (hx : x ∈ T) (hy : y ∈ U)
    (h : ∀ z ∉ ({x,y} : Set X),ContinuousAt σ.correction z)
    (hp : LogPole c 0 σ.correction) (hq : LogPole d 0 σ.correction) :
    Function.Surjective (fun t : sec M.sheaf ⊤ => (value M e hx t,value M f hy t)) := by
  apply formula_191_pair (σ.multiplier g) M hne e f hx hy (support_of_continuous g F h)
  · simpa only [Nat.zero_add,pow_one] using pole_ideal g F c hp
  · simpa only [Nat.zero_add,pow_one] using pole_ideal g F d hq
  exact nadel_one g M F eF hg ha hk
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
