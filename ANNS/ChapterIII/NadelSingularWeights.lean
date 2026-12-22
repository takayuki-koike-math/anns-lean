module

public import ANNS.ChapterIII.NadelSmoothTwist
public import ANNS.ChapterIII.MultiplierFrameGluing

/-! # ANNS III.2.134. Local psh plus smooth weights of a singular Hermitian line bundle -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

open HolBundle HolBundle.Presentation Bundle
open scoped ContDiff
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    (s : P.SingularMetric)

def frameWeight (a : P.Display) (y : X) : EReal := s.weight a y

def twist (u : X → WithBot ℝ) (v : X → ℝ) (y : X) := extended (u y) + (v y : EReal)

/-- The equality uses real representatives of line weights. On the psh side it
allows poles on a set of volume zero. One local frame suffices at each point. -/
def PshWeights (s : P.SingularMetric) : Prop :=
  ∀ x,∃ (a : P.Display) (U : Opens X) (u : X → WithBot ℝ) (v : X → ℝ),
    x ∈ U ∧ U ≤ a.base ∧ A.PshOn u U ∧ A.RealCOn ∞ v U ∧
    frameWeight s a ∘ a.e.symm =ᵐ[volume.restrict (Atlas.Potential.region a.chart U : Set _)]
      twist u v ∘ a.e.symm

theorem mass_in_frame (a : P.Display) (hx : x ∈ a.base) :
    LocalMass A (frameWeight s a) f x ↔ LocalMass A s.extended f x := by
  apply localMass_shift (s.reference_continuous a hx)
  exact Eventually.of_forall fun _ ↦ EReal.coe_add _ _

theorem PshWeights.models {s : P.SingularMetric} (h : PshWeights s) : LocallyEquivalentToPsh A s.extended := by
  intro x
  obtain ⟨a,U,u,v,hx,hU,hu,hv,he⟩ := h x
  refine ⟨U,u,hx,hu,fun y hy f ↦ ?_⟩
  have ht : LocalMass A (twist u v) f y ↔ LocalMass A (extended ∘ u) f y :=
    localMass_shift (hv y hy).continuousAt (Eventually.of_forall fun _ ↦ rfl)
  have hm := localMass_ae (f := f) a.admitted (a.source (hU hy)) hy he
  exact ht.symm.trans (hm.symm.trans (mass_in_frame s a (hU hy)))

theorem positive_weights (hp : s.Semipositive) : PshWeights s := by
  intro x
  obtain ⟨a,hx⟩ := P.displays_cover x
  have hr := s.represents_weight a hp
  refine ⟨a,a.base,s.pshWeight a hp,fun _ ↦ 0,hx,le_rfl,hr.valid.psh,
    fun y _ ↦ (show ContDiffAt ℝ ∞ (fun _ ↦ (0 : ℝ)) ((A.chart y).e y) from contDiffAt_const),?_⟩
  filter_upwards [hr.ae] with z hz
  simp only [Function.comp_apply,twist,EReal.coe_zero,add_zero]
  exact congrArg extended hz.symm

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
