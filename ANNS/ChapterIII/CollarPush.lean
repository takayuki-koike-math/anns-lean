module

public import ANNS.ChapterIII.CollarSpeed

/-! # ANNS III.2.158. Compactly supported transverse displacements in manifold coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1480000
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
variable (B : Region A) (u : H B.a.dim)

/-- Displacement in a fixed coordinate direction, supported strictly
    inside the chosen ball. The definition away from time zero need
    not be a global flow. -/
def push (x : X × ℝ) : X :=
  if x.1 ∈ B.a.e.source then
    B.a.e.symm (B.a.e x.1 + (x.2 * B.cutoff x.1) • u)
  else x.1

theorem push_start (x : X) : push B u (x,0) = x := by
  by_cases h : x ∈ B.a.e.source
  · simp [push,h,B.a.e.left_inv h]
  simp [push,h]

theorem push_zero (i : B.cutoff p = 0) (t : ℝ) : push B u (p,t) = p := by
  by_cases h : p ∈ B.a.e.source
  · simp [push,h,i,B.a.e.left_inv h]
  simp [push,h]

theorem push_outside [T2Space X] (h : p ∉ B.dom) :
    push B u =ᶠ[𝓝 (p,(0:ℝ))] Prod.fst := by
  have i : p ∉ tsupport B.cutoff := fun l => h (B.support l)
  filter_upwards [continuousAt_fst.eventually
    (notMem_tsupport_iff_eventuallyEq.mp i)] with z hz
  exact push_zero B u hz z.2

theorem push_continuous [T2Space X] (d : Coordinates A) (x : X) :
    ContinuousAt (push B u) (x,0) := by
  by_cases e : x ∈ B.dom
  · let f (z : X × ℝ) := B.a.e z.1 + (z.2 * B.cutoff z.1) • u
    have r : ContinuousAt f (x,0) :=
      ((B.a.e.continuousAt e.1).comp continuousAt_fst).add
        ((continuousAt_snd.mul ((B.continuous d).continuousAt.comp continuousAt_fst)).smul
          continuousAt_const)
    have k := (B.a.e.continuousAt_symm (B.a.e.map_source e.1)).comp_of_eq r
      (show f (x,0) = B.a.e x by simp [f])
    apply k.congr
    filter_upwards [continuousAt_fst.eventually
      (B.a.e.open_source.eventually_mem e.1)] with z hz
    exact (ite_eq_left hz).symm
  exact continuousAt_fst.congr (push_outside B u e).symm

theorem push_germ [T2Space X] (d : Coordinates A) (i : p ∈ a.e.source) :
    Germ (model a (push B u)) (a.e p,0) := by
  have r := (frame a).tendsto_symm (x := (p,0)) ⟨i,trivial⟩
  by_cases l : p ∈ B.dom
  · let z : H a.dim × ℝ := (a.e p,0)
    let F (w : H a.dim × ℝ) :=
      B.a.e (a.e.symm w.1) + (w.2 * B.cutoff (a.e.symm w.1)) • u
    have q : F z = B.a.e p := by simp [F,z,a.e.left_inv i]
    have g : Germ F z := by
      have c : Germ ((B.a.e ∘ a.e.symm) ∘ Prod.fst) z :=
        (Germ.transition i l.1).comp (f := Prod.fst) (z := z) (Germ.of_smooth contDiff_fst)
      have k : Germ ((B.cutoff ∘ a.e.symm) ∘ Prod.fst) z :=
        (Germ.scalar (Smooth.of_extends (B.smooth d)) i).comp (f := Prod.fst) (z := z) (Germ.of_smooth contDiff_fst)
      filter_upwards [c,k] with y hy ey
      exact ContDiffAt.add hy ((contDiffAt_snd.mul ey).smul contDiffAt_const)
    apply ((Germ.transition (a := B.a) l.1 i).comp_eq g q).congr
    filter_upwards [r.eventually (continuousAt_fst.eventually
      (B.a.e.open_source.eventually_mem l.1))] with y hy
    change a.e (push B u ((frame a).symm y)) = _
    rw [push,ite_eq_left hy]
    rfl
  apply ((Motion.zero A).local_smooth a p i).congr
  exact ((push_outside B u l).comp_tendsto r).fun_comp a.e

theorem motion_push [T2Space X] (d : Coordinates A) : Motion A (push B u) :=
  ⟨push_start B u,push_continuous B u d,fun _ _ h => push_germ B u d h⟩

end ANNS.ChapterIII.Bumping.Collar

