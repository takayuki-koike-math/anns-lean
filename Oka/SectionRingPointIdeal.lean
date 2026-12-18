module

public import Oka.SectionRingKernel
public import Oka.AnalyticSpacePoint
public import Oka.GlobalZerosFinite

/-! A point ideal is finitely generated and gives the full maximal ideal on the stalk of an arbitrary Stein space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.SectionRing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein StalkRing RegularSequence AnalyticSpace SteinFactor
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {d n : ℕ}

open IsLocalRing

abbrev vanishing (x : X) : Ideal (Obj X) := RingHom.ker (eval x).toRingHom

theorem vanishing_iff (x : X) (s : Obj X) : s ∈ vanishing x ↔ eval x s = 0 := Iff.rfl

theorem vanishing_maximal (x : X) : (vanishing x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun z => ⟨X.scalars z,eval_scalar x z⟩)

theorem vanishing_point (x : X) :
    vanishing x = kernel (pointIn x) := by
  ext s
  rw [vanishing_iff]
  constructor
  · intro e
    change Transfer.pull (pointIn x).lift.σ ⊤ s = 0
    apply GermFamily.germ_ext
    intro y
    have h : global X.R ((pointIn x).base y) s ∈ RingHom.ker ((pointIn x).stalkMap y) := by
      rw [pt_kernel,mem_maximal]
      exact e
    rw [map_zero]
    exact (pullAt_global (pointIn x).lift y s).symm.trans h
  · intro e
    change map (pointIn x) s = 0 at e
    exact (eval_map (pointIn x) s star).symm.trans (by rw [e,map_zero])

theorem vanishing_stalk (H : IsStein X.A) (x : X) :
    Ideal.map (global X.R x) (vanishing x) = maximalIdeal (X.LocalRing x) := by
  rw [vanishing_point]
  exact (congrFun (image_ideal H (pointIn x) (pt_closed (pointIn x)).proper) x).trans
    ((pointIdeal_here x).trans (StalkRing.maximal_eq X.T X.atlas x))

theorem vanishing_fg (H : IsStein X.A) (x : X) : (vanishing x).FG := by
  have e : vanishing x = Nullstellensatz.zeroIdeal X.T {x} := by
    ext s
    rw [vanishing_iff,eval_eq]
    exact ⟨fun h _ v => (show _ = x from v).symm ▸ h,fun h => h x rfl⟩
  rw [e]
  exact GlobalZeros.finite_zero X.T X.atlas H X.coherent
    (X.atlas.analytic_finite (Set.finite_singleton x)) isCompact_singleton
end Oka.Grauert.AnalyticSpace.SectionRing
