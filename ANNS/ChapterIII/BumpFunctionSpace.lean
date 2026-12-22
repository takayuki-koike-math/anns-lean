module

public import ANNS.ChapterIII.BumpLocalFunctions

/-! # ANNS III.2.181. Closedness for the compact convergence topology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support

theorem tests (l : Coordinates A) :
    Regular A f ↔ ∀ c : Coordinate A,
      f.comp (back c U) ∈ Holomorphic.compactAlgebra (region c U) := by
  refine ⟨fun u c => localized c u,fun h => ?_⟩
  apply regular_iff.mpr
  apply Convexity.hol_local
  intro x hx
  obtain ⟨c,j⟩ := l x
  let W := U ⊓ c.source
  have p : Presentation (onOpen A W) (fun y : W => c.e y.val) :=
    (chart_of_le A (show W ≤ c.source from inf_le_right)).presentation c.pres
  let g := Holomorphic.fill (region c U) (f.comp (back c U))
  have k : AnalyticOnNhd ℂ g (region c U) := Holomorphic.fill_analytic.mp (h c)
  obtain ⟨s,e⟩ := p.pull ⊤ g (fun y _ => k _ (mem_region c y.property.2 y.property.1))
  refine ⟨W,inf_le_left,⟨hx,j⟩,ρ A.R (Open.up_top W) s,fun y => ?_⟩
  rw [A.res]
  have i := e ⟨y,trivial⟩
  let z : region c U := ⟨c.e y.val,mem_region c y.property.2 y.property.1⟩
  have a : (back c U z) = (⟨y.val,y.property.1⟩ : U) := Subtype.ext (c.e.left_inv y.property.2)
  exact i.trans ((Holomorphic.fill_apply (f.comp (back c U)) z).trans
    ((congrArg f a).trans (extend_val f _).symm))

theorem closed (l : Coordinates A) (U : Opens X) :
    IsClosed {f : C(U,ℂ) | Regular A f} := by
  simp_rw [tests l]
  rw [ofPred_forall]
  exact isClosed_iInter (fun c => (Holomorphic.compactAlgebra_closed (region c U)).preimage
    (ContinuousMap.continuous_precomp (back c U)))

variable (a : Atlas A)

/-- Holomorphic functions with their actual compact convergence topology. -/
def space {X : Type} [TopologicalSpace X] {A : Functions X} (a : Atlas A)
    (U : Opens X) : Submodule ℂ C(U,ℂ) where
  carrier := {f | Regular A f}
  zero_mem' := ⟨0,fun _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨s,e⟩ ⟨t,d⟩
    exact ⟨s+t,fun x => (map_add _ _ _).trans (congrArg₂ (· + ·) (e x) (d x))⟩
  smul_mem' := by
    rintro z f ⟨s,e⟩
    refine ⟨(ρ A.R le_top (a.scalars z))*s,fun x => ?_⟩
    rw [map_mul,A.res,a.ev_scalars,e]
    rfl

theorem complete (l : Coordinates A) [LocallyCompactSpace X] (U : Opens X) :
    CompleteSpace (space a U) := by
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact (closed l U).completeSpace_coe

end ANNS.ChapterIII.Bumping.Runge

