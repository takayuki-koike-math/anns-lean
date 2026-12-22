module

public import ANNS.ChapterIII.BumpTangentSum
public import ANNS.ChapterIII.BumpConstruction

/-! # ANNS III.2.158. Smooth local defining functions, oriented by the domain -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1460000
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

namespace Coordinate

abbrev edge (a : Coordinate A) (U : Opens X) :=
  a.e.symm ⁻¹' frontier (U : Set X)

/-- A local smooth defining function in a single compatible chart.
    The side is fixed by the open set, including when it has several components. -/
structure Definer (a : Coordinate A) (U : Opens X) (p : X) (φ : H a.dim → ℝ) : Prop where
  mem : p ∈ a.e.source
  eqn : Defining.Defines (a.edge U) ⊤ φ (a.e p)
  side : ∀ᶠ y in 𝓝 p, y ∈ U ↔ φ (a.e y) < 0

namespace Definer

theorem smooth (h : a.Definer U p φ) : ContDiffAt ℝ ∞ φ (a.e p) :=
  h.eqn.regularity.self_of_nhds

theorem raise_definer (h : a.Definer U p φ) (i : 0 < t) :
    a.Definer U p (raise t ∘ φ) := by
  refine ⟨h.mem,⟨h.eqn.mem,?_,?_,?_⟩,?_⟩
  · filter_upwards [h.eqn.regularity] with z hz
    exact (raise_smooth t).contDiffAt.comp z hz
  · filter_upwards [h.eqn.zeroSet] with z hz
    exact hz.trans (raise_zero i (φ z)).symm
  · rw [raised_derivative (h.smooth.of_le (by simp)) h.eqn.zero i]
    exact h.eqn.regular
  filter_upwards [h.side] with y hy
  exact hy.trans (raise_negative i (φ (a.e y))).symm

theorem strictify (h : a.Definer U p φ) (l : Tangential φ (a.e p)) :
    ∃ ψ, a.Definer U p ψ ∧ StrictAt (Plane.ofReal ψ) (a.e p) := by
  obtain ⟨t,i,e⟩ := l.amplify (h.smooth.of_le (by simp))
  exact ⟨_,h.raise_definer i,e⟩

theorem near (h : a.Definer U p φ) :
    ∀ᶠ y in 𝓝 p, y ∈ frontier (U : Set X) → a.Definer U y φ := by
  filter_upwards [a.e.open_source.mem_nhds h.mem,
    (a.e.continuousAt h.mem).eventually (h.eqn.near (by simp)),
    h.side.eventually_nhds] with y hy e b fy
  exact ⟨hy,e (show a.e.symm (a.e y) ∈ frontier (U : Set X) by
    rwa [a.e.left_inv hy]),b⟩

end Definer
end Coordinate

/-- The geometric hypothesis in III.2.158. Only one local defining
    function in one chart at each point is requested. -/
def StrongBoundary (A : Functions X) (U : Opens X) : Prop :=
  ∀ x ∈ frontier (U : Set X), ∃ (a : Coordinate A) (φ : H a.dim → ℝ),
    a.Definer U x φ ∧ Tangential φ (a.e x)

structure Piece (A : Functions X) (U : Opens X) where
  b : Region A
  φ : H b.a.dim → ℝ
  smooth : ∀ z ∈ ball b.c b.r, ContDiffAt ℝ ∞ φ z
  side : ∀ y ∈ b.dom, y ∈ U ↔ φ (b.a.e y) < 0
  boundary : ∀ y ∈ b.dom, y ∈ frontier (U : Set X) →
    b.a.Definer U y φ ∧ StrictAt (Plane.ofReal φ) (b.a.e y)

theorem StrongBoundary.piece (h : StrongBoundary A U) (x : X)
    (hx : x ∈ frontier (U : Set X)) : ∃ D : Piece A U, D.b.cutoff x = 1 := by
  obtain ⟨a,φ,m,l⟩ := h x hx
  obtain ⟨ψ,d,t⟩ := m.strictify l
  have u := (a.e.open_target.eventually_mem (a.e.map_source m.mem)).and
    (t.near.and (Eventually.and d.eqn.regularity
      ((a.e.tendsto_symm m.mem).eventually (d.side.and d.near))))
  obtain ⟨r,i,g⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  let b : Region A := ⟨a,a.e x,r,i,fun _ hz => (g hz).1⟩
  have e (y) (hy : y ∈ b.dom) := g (show a.e y ∈ closedBall (a.e x) r from ball_subset_closedBall hy.2)
  refine ⟨⟨b,ψ,fun _ hz => (g (ball_subset_closedBall hz)).2.2.1,?_,?_⟩,?_⟩
  · intro y hy
    simpa only [a.e.left_inv hy.1] using (e y hy).2.2.2.1
  · intro y hy fy
    have n := (e y hy).2.2.2.2
    rw [a.e.left_inv hy.1] at n
    exact ⟨n fy,(e y hy).2.1⟩
  · have q : b.cutoff (a.e.symm (a.e x)) = 1 := b.center
    rwa [a.e.left_inv m.mem] at q

end ANNS.ChapterIII.Bumping.Support
