module

public import ANNS.ChapterIII.CollarAlong

/-! # ANNS III.2.158. Differentials of the time and height coordinate changes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1530000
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

/-- Replace the time coordinate by the value at the displaced point. -/
def entry (v : X → ℝ) (P : X × ℝ → X) (z : X × ℝ) := (z.1,v (P z))

/-- Keep the value at the starting point as the transverse coordinate. -/
def finish (v : X → ℝ) (P : X × ℝ → X) (z : X × ℝ) := (P z,v z.1)

namespace Motion

theorem entry_local (h : Motion A P) (v : X → ℝ) (i : p ∈ a.e.source) :
    expr a (entry v P) =ᶠ[𝓝 (a.e p,0)]
      fun z => (z.1,(v ∘ a.e.symm) (model a P z)) := by
  filter_upwards [h.model_inside i,continuousAt_fst.eventually
    (a.e.eventually_right_inverse (a.e.map_source i))] with z hz eq
  exact Prod.ext eq (congrArg v hz.symm)

theorem entry_germ (h : Motion A P) (d : Smooth A v) (i : p ∈ a.e.source) :
    Germ (expr a (entry v P)) (a.e p,0) := by
  have l := (Germ.scalar d i).comp_eq (h.local_smooth _ _ i) (h.model_zero (a.e.map_source i))
  exact ((Germ.of_smooth contDiff_fst).pair l).congr (h.entry_local v i)

theorem entry_linear (h : Motion A P) (d : Smooth A v) (i : p ∈ a.e.source)
    (u : H a.dim × ℝ) :
    fderiv ℝ (expr a (entry v P)) (a.e p,0) u =
      (u.1,fderiv ℝ (v ∘ a.e.symm) (a.e p) u.1 + u.2 * speed v P p) := by
  let z : H a.dim × ℝ := (a.e p,0)
  have m : model a P z = a.e p := h.model_zero (a.e.map_source i)
  have l : DifferentiableAt ℝ (v ∘ a.e.symm) (model a P z) := by
    rw [m]
    exact (Germ.scalar d i).diff
  have f := l.hasFDerivAt.comp z (h.local_smooth _ _ i).diff.hasFDerivAt
  rw [m] at f
  have q := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk f).congr_of_eventuallyEq
    (h.entry_local v i)
  rw [q.fderiv]
  change (u.1,fderiv ℝ (v ∘ a.e.symm) (a.e p)
    (fderiv ℝ (model a P) (a.e p,0) u)) = _
  rw [h.total i,map_add,map_smul,smul_eq_mul,h.speed_eq d i]

theorem finish_germ (h : Motion A P) (d : Smooth A v) (i : p ∈ a.e.source) :
    Germ (expr a (finish v P)) (a.e p,0) := by
  have k : Germ ((v ∘ a.e.symm) ∘ Prod.fst) (a.e p,(0:ℝ)) :=
    (Germ.scalar d i).comp (f := Prod.fst) (z := (a.e p,(0:ℝ))) (Germ.of_smooth contDiff_fst)
  exact (h.local_smooth _ _ i).pair k

theorem finish_linear (h : Motion A P) (d : Smooth A v) (i : p ∈ a.e.source)
    (u : H a.dim × ℝ) :
    fderiv ℝ (expr a (finish v P)) (a.e p,0) u =
      (u.1 + u.2 • velocity a P p,fderiv ℝ (v ∘ a.e.symm) (a.e p) u.1) := by
  let z : H a.dim × ℝ := (a.e p,0)
  have k := (Germ.scalar d i).diff.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have g := (h.local_smooth a p i).diff.hasFDerivAt.prodMk k
  have l : HasFDerivAt (expr a (finish v P)) _ z := g
  rw [l.fderiv]
  exact Prod.ext (h.total i u) rfl

end Motion

end ANNS.ChapterIII.Bumping.Collar
