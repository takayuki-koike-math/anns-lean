module

public import ANNS.ChapterIII.CollarMotion

/-! # ANNS III.2.158. Addition of transversal velocities -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Collar

open Set Filter Metric ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open Oka.Stein Oka.Grauert
open ANNS.ChapterIII.Bumping.Support
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {K : Set X} {U W : Opens X} {v : X → ℝ}
    {p : X} {a b : Coordinate A}
variable {P Q : X × ℝ → X}

def speed (v : X → ℝ) (P : X × ℝ → X) (x : X) : ℝ :=
  deriv (fun t => v (P (x,t))) 0

def velocity (a : Coordinate A) (P : X × ℝ → X) (p : X) :=
  fderiv ℝ (model a P) (a.e p,0) (0,1)

namespace Motion

theorem horizontal (h : Motion A P) (i : p ∈ a.e.source) (z : H a.dim) :
    fderiv ℝ (model a P) (a.e p,0) (z,0) = z := by
  let L := ContinuousLinearMap.inl ℝ (H a.dim) ℝ
  have k : model a P ∘ L =ᶠ[𝓝 (a.e p)] id := by
    filter_upwards [a.e.open_target.mem_nhds (a.e.map_source i)] with w hw
    exact h.model_zero hw
  have d : DifferentiableAt ℝ (model a P) (L (a.e p)) := (h.local_smooth _ _ i).diff
  have m := k.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ d L.differentiableAt,L.fderiv,fderiv_id] at m
  exact congrArg (fun u : H a.dim →L[ℝ] H a.dim => u z) m

theorem total (h : Motion A P) (i : p ∈ a.e.source) (z : H a.dim × ℝ) :
    fderiv ℝ (model a P) (a.e p,0) z = z.1 + z.2 • velocity a P p := by
  calc
    _ = fderiv ℝ (model a P) (a.e p,0) ((z.1,0) + z.2 • ((0,1) : H a.dim × ℝ)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add,map_smul,h.horizontal i]; rfl

theorem speed_eq (h : Motion A P) (d : Smooth A v) (i : p ∈ a.e.source) :
    speed v P p = fderiv ℝ (v ∘ a.e.symm) (a.e p) (velocity a P p) := by
  let L (t : ℝ) := (a.e p,t)
  have l : HasDerivAt L (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) (a.e p)).prodMk (hasDerivAt_id' _)
  have b : HasDerivAt (model a P ∘ L) (velocity a P p) 0 :=
    (h.local_smooth a p i).diff.hasFDerivAt.comp_hasDerivAt _ l
  have k : (model a P ∘ L) 0 = a.e p := h.model_zero (a.e.map_source i)
  have t : DifferentiableAt ℝ (v ∘ a.e.symm) ((model a P ∘ L) 0) := by
    rw [k]
    exact (Germ.scalar d i).diff
  have e := t.hasFDerivAt.comp_hasDerivAt _ b
  rw [k] at e
  apply HasDerivAt.deriv
  apply e.congr_of_eventuallyEq
  filter_upwards [l.continuousAt.eventually (h.model_inside i)] with u hu
  change v (P (p,u)) = v (a.e.symm (model a P (L u)))
  rw [hu]
  change v (P (p,u)) = v (P (a.e.symm (a.e p),u))
  rw [a.e.left_inv i]

theorem velocity_follow (l : Motion A Q) (h : Motion A P) (i : p ∈ a.e.source) :
    velocity a (follow Q P) p = velocity a P p + velocity a Q p := by
  let B (z : H a.dim × ℝ) := (model a P z,z.2)
  let z : H a.dim × ℝ := (a.e p,0)
  have hz : B z = z := Prod.ext (h.model_zero (a.e.map_source i)) rfl
  have r : DifferentiableAt ℝ (model a Q) (B z) := by
    rw [hz]
    exact (l.local_smooth _ _ i).diff
  have g := (h.local_smooth _ _ i).diff.hasFDerivAt.prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have k := (r.hasFDerivAt.comp z g).congr_of_eventuallyEq (h.model_follow i Q)
  rw [hz] at k
  unfold velocity
  rw [k.fderiv]
  change fderiv ℝ (model a Q) (a.e p,0) (velocity a P p,1) = _
  rw [l.total i]
  simp only [one_smul]
  rfl

theorem speed_follow (l : Motion A Q) (h : Motion A P) (d : Smooth A v)
    (c : Coordinates A) (x : X) :
    speed v (follow Q P) x = speed v P x + speed v Q x := by
  obtain ⟨b,i⟩ := c x
  rw [(l.comp h).speed_eq d i,l.velocity_follow h i,map_add,h.speed_eq d i,l.speed_eq d i]

end Motion

end ANNS.ChapterIII.Bumping.Collar
