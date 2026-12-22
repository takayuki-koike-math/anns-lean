module

public import ANNS.ChapterIII.BumpGlue

/-! # ANNS III.2.158. A uniform parameter and a smooth strict defining function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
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

/-- Differential nonzero in a compatible coordinate. This formulation
    does not require that the manifold have a constant dimension. -/
def Regular (A : Functions X) (v : X → ℝ) (p : X) : Prop :=
  ∃ a : Coordinate A, p ∈ a.e.source ∧ fderiv ℝ (v ∘ a.e.symm) (a.e p) ≠ 0

structure StrictDefiner (A : Functions X) (v : X → ℝ) (U : Opens X) : Prop where
  smooth : Smooth A v
  regular : ∀ x ∈ frontier (U : Set X), Regular A v x
  defines : Defines A v U

theorem Smooth.joint (d : Smooth A v) (m : p ∈ a.e.source)
    (h : StrictAt (Plane.ofReal (v ∘ a.e.symm)) (a.e p)) :
    CkStrictAt A 2 v p := by
  obtain ⟨D,i,o,k⟩ := _root_.mem_nhds_iff.mp
    ((a.e.open_target.eventually_mem (a.e.map_source m)).and h.near)
  refine ⟨a.patch m,D,v ∘ a.e.symm,o,k,⟨?_,fun _ hz => (i hz).2⟩,?_⟩
  · intro y hy
    exact ((d _ _ (i hy).1).of_le (by simp)).contDiffWithinAt
  filter_upwards [a.e.eventually_left_inverse m] with x hx
  exact congrArg v hx.symm

theorem GlobalDefiner.parameter (h : GlobalDefiner A U v)
    (k : IsCompact (closure (U : Set X))) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ frontier (U : Set X), ∀ s ≥ t,
      CkStrictAt A 2 (raise s ∘ v) x := by
  have z := k.of_isClosed_subset isClosed_frontier frontier_subset_closure
  apply uniform_parameter z (fun t x => CkStrictAt A 2 (raise t ∘ v) x)
  intro x hx
  obtain ⟨a,m,_,l⟩ := h.levi x hx
  obtain ⟨t,i,b⟩ := l.amplify ((h.smooth a _ (a.e.map_source m)).of_le (by simp))
  refine ⟨t,i,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (a.e.open_source.mem_nhds m),
    mem_nhdsWithin_of_mem_nhds ((a.e.continuousAt m).eventually b.near)] with y hy ly s r
  apply (h.smooth.comp s).joint (a := a) hy
  exact raised_mono ((h.smooth _ _ (a.e.map_source hy)).of_le (by simp)) i r ly

theorem GlobalDefiner.strictify (h : GlobalDefiner A U v)
    (k : IsCompact (closure (U : Set X))) : ∃ w, StrictDefiner A w U := by
  obtain ⟨t,i,q⟩ := h.parameter k
  refine ⟨raise t ∘ v,h.smooth.comp t,?_,?_⟩
  · intro x hx
    obtain ⟨a,m,l,_⟩ := h.levi x hx
    refine ⟨a,m,?_⟩
    have g : (v ∘ a.e.symm) (a.e x) = 0 := by
      rw [Function.comp_apply,a.e.left_inv m,h.zero x hx]
    change fderiv ℝ (raise t ∘ (v ∘ a.e.symm)) (a.e x) ≠ 0
    rw [raised_derivative ((h.smooth a _ (a.e.map_source m)).of_le (by simp)) g i]
    exact l
  intro x hx
  refine ⟨(raise_zero i _).mpr (h.zero _ hx),q _ hx t le_rfl,?_⟩
  filter_upwards [h.side x hx] with y hy
  exact hy.trans (raise_negative i (v y)).symm

theorem StrongBoundary.strictify [T2Space X] (h : StrongBoundary A U) (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) : ∃ v, StrictDefiner A v U := by
  obtain ⟨v,g⟩ := h.glue d k
  exact g.strictify k

theorem StrongBoundary.bumpable [T2Space X] (h : StrongBoundary A U) (d : Coordinates A)
    (k : IsCompact (closure (U : Set X))) : Bumpable A U := by
  obtain ⟨v,g⟩ := h.strictify d k
  exact g.defines.bumpable d k

end ANNS.ChapterIII.Bumping.Support
