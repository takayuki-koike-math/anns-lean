module

public import ANNS.ChapterIII.EmbeddedCutoff
public import ANNS.ChapterIII.BumpBand

/-! # ANNS III.2.157. Strict supports stable under cutoff perturbations on a singular space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open scoped Manifold
variable {K L : Set X} {q : X} {a : Patch A p} {r t c d : ℝ}
variable {w : X → ℝ}

namespace Ball
variable {b : Ball A}

/-- A positive representative on the full closed ball. Its equality
    with the given potential is required only along the embedded space. -/
def Good (b : Ball A) (v : X → ℝ) : Prop :=
  ∃ (f : H b.a.dim → ℝ) (B : Hess b.a.dim),
    PositiveOn B f (closedBall b.center b.r) ∧ ∀ y : b.dom, v y.val = f (b.j y)

theorem at_strict (s : CkStrictAt A 2 v p) :
    ∃ b : Ball A, b.Good v ∧ b.cutoff p = 1 := by
  obtain ⟨a,S,g,o,i,⟨l,k⟩,e⟩ := s
  have w := positive_near (l.contDiffAt (o.mem_nhds i)) (k _ i)
  obtain ⟨Z,z,t⟩ := isLocallyClosedAt_iff_exists_isClosed_eventuallyEqSet.mp
    (a.locallyClosed.isLocallyClosedAt a.center)
  obtain ⟨r,h,q⟩ := nhds_basis_closedBall.mem_iff.mp
    (w.and (t.and (a.neighborhood e)))
  let b : Ball A := ⟨p,a,r,h,Z,z,fun _ hz => (q hz).2.1⟩
  refine ⟨b,⟨g,hessian g (a.j p),fun _ hz => (q hz).1,?_⟩,b.one⟩
  intro y
  exact (q (ball_subset_closedBall y.property.2)).2.2 y.val y.property.1 rfl

theorem Good.shift (h : b.Good v) (t : ℝ) : b.Good (fun x => v x - t) := by
  obtain ⟨g,B,f,e⟩ := h
  exact ⟨_,B,f.shift t,fun y => congrArg (· - t) (e y)⟩

theorem Good.perturb [T2Space X] (h : b.Good v) (d : Ball A) :
    ∀ᶠ t : ℝ in 𝓝 0, b.Good (fun x => v x - t * d.cutoff x) := by
  obtain ⟨f,B,s,e⟩ := h
  obtain ⟨g,k,j⟩ := b.lift d
  obtain ⟨ε,l,t⟩ := s.perturb (isCompact_closedBall _ _) (fun z _ => k.contDiffAt (x := z))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) l] with a ha
  refine ⟨_,B,t a (by simpa [Metric.mem_ball,Real.dist_eq] using ha),fun y => ?_⟩
  exact congrArg₂ (· - ·) (e y) (congrArg (a * ·) (j _ (b.subset y.property)))

theorem Good.supported (h : b.Good v) :
    Supported (onOpen A b.dom) (fun y => v y.val) := by
  obtain ⟨g,B,q,e⟩ := h
  have t := (q.mono ball_subset_closedBall).supports isOpen_ball (convex_ball b.center b.r)
  rw [show (fun y : b.dom => v y.val) = g ∘ b.j from funext e]
  exact t.supported b.pres fun y => y.property.2

open ComplexGeometry.AnalyticGeometry.Contraction (sublevel)

theorem Good.stein (h : b.Good v) (d : Continuous v) (t : ℝ) :
    SteinOpen A (sublevel d t ⊓ b.dom) := by
  let i : sublevel d t ⊓ b.dom ≤ b.dom := inf_le_right
  apply h.supported.stein (chart_of_le A i) b.stein (d.comp continuous_subtypeVal)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property.1
  exact fun e => ⟨⟨y.val,e,y.property⟩,rfl⟩

end Ball

end ANNS.ChapterIII.Bumping.Support.Embedded

