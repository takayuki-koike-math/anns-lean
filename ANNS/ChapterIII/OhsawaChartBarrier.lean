module

public import ANNS.ChapterIII.OhsawaGermChange

/-! # ANNS III.2.192. Intrinsic inequalities and the germ of the Levi condition in an arbitrary chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}

theorem LeviGood.chart (h : LeviGood b ρ x) (d : A.RealCAt ∞ ρ x)
    (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) :
    TangentialNonnegative (ρ ∘ a.symm) (a x) := by
  intro v hv
  rw [form_shift d ha m (b.admitted x) (b.mem x)]
  apply h
  change del (ρ ∘ a.symm) (a x) v = 0 at hv
  rw [del_shift d ha m (b.admitted x) (b.mem x)] at hv
  exact hv

theorem Equation.nonnegative (d : Equation A Ω ρ) (l : LeviBoundary b Ω)
    (m : x ∈ ∂₀ Ω) (ha : A.Admits ⟨n,a⟩) (u : x ∈ a.source) :
    ∀ᶠ z in 𝓝 (a x), (ρ ∘ a.symm) z = 0 → TangentialNonnegative (ρ ∘ a.symm) z := by
  filter_upwards [(a.tendsto_symm u).eventually (d.signed x m).zero,
    a.open_target.eventually_mem (a.map_source u)] with z hz k e
  have i := l.apply (d.signed (a.symm z) (hz.mpr e))
  have t := i.chart (d.smooth _ trivial) ha (a.map_target k)
  rwa [a.right_inv k] at t

def BarrierAt (φ ψ : X → ℝ) (c : ℝ) (x : X) :=
  Dominates (g.val x) (levi b φ x) (del (ψ ∘ (b.coord x).symm) (b.coord x x)) c

theorem BarrierAt.mono {a₁ : ℝ} (e : a₁ ≤ c) (h : BarrierAt g φ ψ a₁ x) : BarrierAt g φ ψ c x :=
  Dominates.mono h (g.property.1 x) e

theorem barrier_at (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) (h : A.RealCAt ∞ φ x)
    (e : A.RealCAt ∞ ψ x)
    (l : Dominates (b.matrixIn g.val a (a x)) (Strict.matrix (φ ∘ a.symm) (a x))
      (del (ψ ∘ a.symm) (a x)) c) : BarrierAt g φ ψ c x := by
  intro v
  rw [levi,← b.matrix_self g.val x,metric_shift g (b.admitted x) (b.mem x) ha m,
    Q_shift h (b.admitted x) (b.mem x) ha m,del_shift e (b.admitted x) (b.mem x) ha m]
  exact l _

theorem Equation.real_comp (d : Equation A Ω ρ) (m : x ∈ Ω) {u : ℝ → ℝ}
    (e : ∀ {t}, Thin t → ContDiffAt ℝ ∞ u t) : A.RealCAt ∞ (u ∘ ρ) x := by
  have k : ContDiffAt ℝ ∞ (ρ ∘ (A.chart x).e.symm) ((A.chart x).e x) :=
    d.smooth x trivial
  exact (e (by rw [(A.chart x).e.left_inv (A.mem x)]; exact d.thin x m)).comp _ k

end ANNS.ChapterIII.Ohsawa.Hartogs
