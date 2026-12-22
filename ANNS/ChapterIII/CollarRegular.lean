module

public import ANNS.ChapterIII.CollarLinear

/-! # ANNS III.2.158. Transversality gives both invertible differentials -/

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

namespace Motion
variable (h : Motion A P) (d : Smooth A v)

include h d

theorem entry_regular (c : Coordinates A) (e : v p = 0) (q : 0 < speed v P p) :
    AtSection A (entry v P) (p,0) := by
  refine ⟨by simp [entry,h.start,e],?_,fun _ m => h.entry_germ d m,?_⟩
  · exact continuousAt_fst.prodMk ((d.continuous c).continuousAt.comp (h.cont _))
  intro a i u hu
  change fderiv ℝ (expr a (entry v P)) (a.e p,0) u = 0 at hu
  rw [h.entry_linear d i] at hu
  have s : u.1 = 0 := congrArg Prod.fst hu
  have j : fderiv ℝ (v ∘ a.e.symm) (a.e p) u.1 + u.2 * speed v P p = 0 :=
    congrArg Prod.snd hu
  rw [s,map_zero,zero_add] at j
  exact Prod.ext s ((mul_eq_zero.mp j).resolve_right q.ne')

theorem finish_regular (c : Coordinates A) (e : v p = 0) (q : 0 < speed v P p) :
    AtSection A (finish v P) (p,0) := by
  refine ⟨by simp [finish,h.start,e],(h.cont _).prodMk
    ((d.continuous c).continuousAt.comp continuousAt_fst),fun _ m => h.finish_germ d m,?_⟩
  intro a i u hu
  change fderiv ℝ (expr a (finish v P)) (a.e p,0) u = 0 at hu
  rw [h.finish_linear d i] at hu
  let D := fderiv ℝ (v ∘ a.e.symm) (a.e p)
  have y : u.1 + u.2 • velocity a P p = 0 := congrArg Prod.fst hu
  have r : D u.1 = 0 := congrArg Prod.snd hu
  have t := congrArg D y
  rw [map_add,map_smul,smul_eq_mul,r,zero_add,map_zero] at t
  have k : 0 < D (velocity a P p) := (h.speed_eq d (a := a) i) ▸ q
  have w := (mul_eq_zero.mp t).resolve_right k.ne'
  rw [w,zero_smul,add_zero] at y
  exact Prod.ext y w

end Motion

end ANNS.ChapterIII.Bumping.Collar
