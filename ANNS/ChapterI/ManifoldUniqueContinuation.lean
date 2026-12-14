module

public import ANNS.ChapterI.AronszajnBall

/-! # I.8.65. From scalar principal part in local frames to global uniqueness. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.UniqueContinuation

open Filter Topology Metric
open scoped ContDiff
variable {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    {B : X → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℝ (B x)]
    (s : V →ₗ[ℝ] (∀ x,B x)) (D : V →ₗ[ℝ] V)

/-- A local expression for an operator on a linear space of sections.
The frame need only detect zero. No analyticity or uniqueness is included. -/
def LocalSystem (b : Module.Basis ι ℝ E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  ∀ x : X,∃ (e : OpenPartialHomeomorph X E) (P : System ι E F) (coord : V →ₗ[ℝ] (E → F)),
    x ∈ e.source ∧ P.basis=b ∧ P.Regular e.target ∧
    (∀ v,ContDiffOn ℝ ∞ (coord v) e.target) ∧
    (∀ v y,y ∈ e.source → (s v y=0 ↔ coord v (e y)=0)) ∧
    ∀ v y,y ∈ e.target → coord (D v) y=P.apply (coord v) y

variable [PreconnectedSpace X] {b : Module.Basis ι ℝ E}

theorem vanishing (h : LocalSystem s D b F) (hAr : BallPrinciple b F)
    {v : V} (hv : D v=0) {x : X} (hx : ∀ᶠ y in 𝓝 x,s v y=0) : s v=0 := by
  funext z
  refine propagate_global (E:=E) (F:=F) (p:=fun w ↦ s v w=0) ?_ hx z
  intro a
  obtain ⟨e,P,c,ha,hb,hp,hs,hc,hd⟩ := h a
  refine ⟨e,c v,ha,hc v,P.propagates e.open_target hp (hb.symm ▸ hAr) (hs v) ?_⟩
  intro y hy
  rw [← hd v y hy,hv,map_zero]
  rfl

theorem uniqueness (h : LocalSystem s D b F) (hAr : BallPrinciple b F)
    {u v : V} (he : D u=D v) {x : X} (hx : ∀ᶠ y in 𝓝 x,s u y=s v y) : s u=s v := by
  have h0 : D (u-v)=0 := by rw [map_sub,he,sub_self]
  have hh : ∀ᶠ y in 𝓝 x,s (u-v) y=0 := by
    filter_upwards [hx] with y hy
    rw [map_sub,Pi.sub_apply,hy,sub_self]
  have hs := vanishing s D h hAr h0 hh
  rwa [map_sub,sub_eq_zero] at hs

theorem harmonic_uniqueness (h : LocalSystem s D b F) (hAr : BallPrinciple b F)
    {u v : V} (hu : D u=0) (hv : D v=0) {U : Set X} (ho : IsOpen U)
    (hn : U.Nonempty) (he : ∀ y ∈ U,s u y=s v y) : s u=s v := by
  obtain ⟨x,hx⟩ := hn
  exact uniqueness s D h hAr (hu.trans hv.symm) ((ho.eventually_mem hx).mono he)

end ANNS.UniqueContinuation
