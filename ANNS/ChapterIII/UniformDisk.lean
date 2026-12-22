module

public import ANNS.ChapterIII.CompactSupremum
public import ANNS.ChapterIII.ShrinkingKernels

/-! # ANNS III.2.86. A common disk for all nearby centers and a uniform majorant on its boundary. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Envelope

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
  {W : Set X} {g h : X → WithBot ℝ} {b : WithBot ℝ} {ι : Type*} {F : ι → X → WithBot ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {a v : E} {z : ℂ} {r δ : ℝ} {u : E → WithBot ℝ} {G : ι → E → WithBot ℝ}

def slide (v : E) (p : ℂ × E) := line p.2 v p.1

theorem slide_cont (v : E) : Continuous (slide v) :=
  continuous_snd.add (continuous_fst.smul continuous_const)

def Fits (U : Set E) (a v : E) (r δ : ℝ) :=
  ∀ y ∈ closedBall a δ,MapsTo (line y v) (closedBall 0 r) U

theorem fit (ho : IsOpen U) (hs : MapsTo (line a v) (closedBall 0 r) U) :
    ∃ δ > 0,Fits U a v r δ := by
  have h : closedBall (0:ℂ) r ×ˢ {a} ⊆ slide v ⁻¹' U := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    change y = a at hy
    subst y
    exact hs hz
  obtain ⟨S,V,_,hv,hd,ha,hv'⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    isCompact_singleton (ho.preimage (slide_cont v)) h
  obtain ⟨δ,hδ,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (ha (mem_singleton a)))
  exact ⟨δ,hδ,fun y hy z hz ↦ hv' (a := (z,y)) ⟨hd hz,ht hy⟩⟩

theorem Fits.mono {s : ℝ} (h : Fits U a v r δ) (hs : s ≤ δ) :
    Fits U a v r s := fun y hy ↦ h y (closedBall_subset_closedBall hs hy)

theorem Fits.center (h : Fits U a v r δ) (hr : 0 < r) (hδ : 0 ≤ δ) :
    a ∈ U := by
  have he := h a (mem_closedBall_self hδ) (mem_closedBall_self hr.le)
  rwa [line_zero] at he

def movingMax (u : E → WithBot ℝ) (a v : E) (δ : ℝ) : ℂ → WithBot ℝ :=
  peak (closedBall a δ) (u ∘ slide v)

variable [ProperSpace E]

theorem moving_upper (hu : ∀ x ∈ U,UpperSemicontinuousAt u x)
    (hs : Fits U a v r δ) (hδ : 0 ≤ δ) :
    UpperSemicontinuousOn (movingMax u a v δ) (closedBall 0 r) :=
  peak_upper (isCompact_closedBall _ _) ⟨a,mem_closedBall_self hδ⟩
    (fun z hz y hy ↦ (hu (slide v (z,y)) (hs y hy hz)).comp (g := slide v) (slide_cont v).continuousAt)

theorem moving_attain (hu : ∀ x ∈ U,UpperSemicontinuousAt u x)
    (hs : Fits U a v r δ) (hδ : 0 ≤ δ) (hz : z ∈ closedBall 0 r) :
    ∃ y ∈ closedBall a δ, movingMax u a v δ z = u (line y v z) ∧
      ∀ w ∈ closedBall a δ,u (line w v z) ≤ movingMax u a v δ z :=
  attain (f := u ∘ slide v) (isCompact_closedBall _ _) ⟨a,mem_closedBall_self hδ⟩
    (fun y hy ↦ (hu (slide v (z,y)) (hs y hy hz)).comp (g := slide v) (slide_cont v).continuousAt)

end ANNS.ChapterIII.Plurisubharmonic.Envelope
