module

public import ANNS.ChapterIII.BumpBoundary

/-! # ANNS III.2.158. Smooth weights and localization of local defining functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
open Hypersurface
variable {t r : ℝ}
variable {a : Coordinate A} {φ : H a.dim → ℝ}

theorem Region.support [T2Space X] (b : Region A) : tsupport b.cutoff ⊆ b.dom := by
  have r : b.profile.rOut < b.r := by change b.r / 2 < b.r; linarith [b.pos]
  let K := closedBall b.c b.profile.rOut
  have l : K ⊆ b.a.e.target := (closedBall_subset_closedBall r.le).trans b.inside
  have c : IsCompact (b.a.e.symm '' K) :=
    (isCompact_closedBall _ _).image_of_continuousOn (b.a.e.continuousOn_symm.mono l)
  have q : Function.support b.cutoff ⊆ b.a.e.symm '' K := by
    intro x hx
    have i := b.localized x hx
    have m : b.a.e x ∈ Function.support b.profile := by
      change b.cutoff x ≠ 0 at hx
      rwa [Region.cutoff,ite_eq_left i.1] at hx
    rw [b.profile.support_eq] at m
    exact ⟨_,ball_subset_closedBall m,b.a.e.left_inv i.1⟩
  apply (closure_minimal q c.isClosed).trans
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨b.a.e.map_target (l hz),?_⟩
  change b.a.e (b.a.e.symm z) ∈ ball b.c b.r
  rw [b.a.e.right_inv (l hz)]
  exact closedBall_subset_ball r hz

/-- Smooth in every compatible chart. -/
def Smooth (A : Functions X) (v : X → ℝ) : Prop :=
  ∀ (a : Coordinate A) (z), z ∈ a.e.target → ContDiffAt ℝ ∞ (v ∘ a.e.symm) z

theorem Smooth.of_extends (s : ∀ x, CkAt A ∞ v x) : Smooth A v := by
  intro a z hz
  have l := a.smooth_coord (a.e.map_target hz) (s _)
  rwa [a.e.right_inv hz] at l

theorem Smooth.comp (s : Smooth A v) (t : ℝ) : Smooth A (raise t ∘ v) := by
  intro a z hz
  exact (raise_smooth t).contDiffAt.comp z (s _ _ hz)

namespace Piece
variable (L : Piece A U)

def term (x : X) := L.b.cutoff x * L.φ (L.b.a.e x)

theorem negative (x : X) (h : x ∈ U) : L.term x ≤ 0 := by
  by_cases i : L.b.cutoff x = 0
  · simp [term,i]
  exact mul_nonpos_of_nonneg_of_nonpos (L.b.nonneg _)
    (((L.side _ (L.b.localized _ i)).mp h).le)

theorem nonnegative (x : X) (h : x ∉ U) : 0 ≤ L.term x := by
  by_cases i : L.b.cutoff x = 0
  · simp [term,i]
  exact mul_nonneg (L.b.nonneg _) (le_of_not_gt (mt (L.side _ (L.b.localized _ i)).mpr h))

theorem vanishes (x : X) (h : x ∈ frontier (U : Set X)) : L.term x = 0 := by
  by_cases i : L.b.cutoff x = 0
  · simp [term,i]
  exact mul_eq_zero_of_right _ (L.boundary _ (L.b.localized _ i) h).1.eqn.zero

theorem smooth_term [T2Space X] (d : Coordinates A) : Smooth A L.term := by
  intro a z hz
  have l := a.e.map_target hz
  by_cases i : a.e.symm z ∈ L.b.dom
  · have h : CkAt A ∞ (L.φ ∘ L.b.a.e) (a.e.symm z) :=
      ⟨L.b.a.patch i.1,ball L.b.c L.b.r,L.φ,isOpen_ball,i.2,
        fun _ hy => (L.smooth _ hy).contDiffWithinAt,EventuallyEq.rfl⟩
    have k := a.smooth_coord l h
    rw [a.e.right_inv hz] at k
    exact (Smooth.of_extends (L.b.smooth d) _ _ hz).mul k
  have e := notMem_tsupport_iff_eventuallyEq.mp
    (show a.e.symm z ∉ tsupport L.b.cutoff from fun m => i (L.b.support m))
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [(a.e.continuousAt_symm hz).eventually e] with y hy
  simp only [Function.comp_apply,term,hy,Pi.zero_apply,zero_mul]

end Piece

end ANNS.ChapterIII.Bumping.Support

