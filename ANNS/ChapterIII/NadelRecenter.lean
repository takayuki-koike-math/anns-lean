module

public import ANNS.ChapterIII.NadelPoleConstruction

/-! # ANNS III.2.134. Translate a fixed window to center the jet at any point -/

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

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


open Atlas Atlas.Pure Plurisubharmonic
open _root_.Metric
variable {d : OpenPartialHomeomorph X (H (n+1))}
    (hd : A.Admits ⟨n+1,d⟩) (hs : ∀ y,y ∈ d.source)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R : ℝ} {w : H (n+1) → WithBot ℝ}

def recenter (x : X) : Center A x n :=
  ⟨d.trans (translate (d x)),admits_shift hd _,⟨hs x,mem_univ _⟩,sub_self _⟩

theorem recenter_source (x y : X) : y ∈ (recenter hd hs x).e.source := ⟨hs y,trivial⟩

theorem recenter_target (ht : d.target ⊆ ball p r) (x : X) :
    (recenter hd hs x).e.target ⊆ ball (p - d x) r := by
  intro z hz
  have h : z + d x ∈ ball p r := ht hz.2
  rw [mem_ball,dist_eq_norm] at h ⊢
  rwa [show z - (p - d x) = z + d x - p by abel]

def windowShift (Ω : Opens (H (n+1))) (a : H (n+1)) : Opens (H (n+1)) :=
  ⟨(fun z ↦ z + a) ⁻¹' (Ω : Set (H (n+1))),
    Ω.isOpen.preimage (show Continuous (fun z ↦ z + a) by fun_prop)⟩

theorem shift_inside (hR : closedBall p R ⊆ Ω) (a : H (n+1)) :
    closedBall (p - a) R ⊆ windowShift Ω a := by
  intro z hz
  apply hR
  change z + a ∈ closedBall p R
  rw [mem_closedBall,dist_eq_norm] at hz ⊢
  rwa [show z + a - p = z - (p - a) by abel]

theorem shift_connected (hc : _root_.IsPreconnected (Ω : Set (H (n+1)))) (a : H (n+1)) :
    _root_.IsPreconnected (windowShift Ω a : Set (H (n+1))) := by
  have he : (windowShift Ω a : Set (H (n+1))) = (fun z ↦ z - a) '' (Ω : Set _) := by
    ext z
    constructor
    · exact fun hz ↦ ⟨z+a,hz,add_sub_cancel_right _ _⟩
    rintro ⟨y,hy,rfl⟩
    change y - a + a ∈ Ω
    rwa [sub_add_cancel]
  rw [he]
  exact hc.image _ (continuous_id.sub continuous_const).continuousOn

theorem shift_psh (hu : Psh Ω w) (a : H (n+1)) :
    Psh (windowShift Ω a) (w ∘ (fun z ↦ z + a)) :=
  proposition_2_83 hu Ω.isOpen (windowShift Ω a).isOpen
    (fun _ _ ↦ analyticAt_id.add analyticAt_const) (fun _ hz ↦ hz)

theorem shift_finite (hne : ∃ z ∈ Ω,w z ≠ ⊥) (a : H (n+1)) :
    ∃ z ∈ windowShift Ω a,(w ∘ (fun z ↦ z + a)) z ≠ ⊥ := by
  obtain ⟨z,hz,h⟩ := hne
  refine ⟨z-a,?_,?_⟩
  · change z-a+a ∈ Ω
    rwa [sub_add_cancel]
  rwa [Function.comp_apply,sub_add_cancel]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
