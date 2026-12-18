module

public import Oka.RingedArrowAnalytic

/-! A commutative square of ringed maps. Source spaces are X and X', base spaces Y and Y'. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}

theorem includeOpen (e : ∀ z : X', f (h z) = k (g z)) (U : Opens Y) :
    pre g (pre k U) ≤ pre h (pre f U) := by
  intro z hz
  change f (h z) ∈ U
  rw [e]
  exact hz

structure Commutes (σ : Ringed.Arrow R S f) (τ : Ringed.Arrow R' S' g)
    (η : Ringed.Arrow R' R h) (κ : Ringed.Arrow S' S k) : Prop where
  square : ∀ z : X', f (h z) = k (g z)
  scalars : ∀ (U : Opens Y) (a : Coeff S U),
    ρ R' (includeOpen square U) (pull η (pre f U) (pull σ U a)) =
      pull τ (pre k U) (pull κ U a)

variable (sq : Commutes σ τ η κ)

abbrev inc (U : Opens Y) : pre g (pre k U) ≤ pre h (pre f U) :=
  includeOpen sq.square U

include sq in
theorem back (U : Opens Y) : pre h (pre f U) ≤ pre g (pre k U) := by
  intro z hz
  change k (g z) ∈ U
  rw [← sq.square]
  exact hz

include sq in
theorem pre_eq (U : Opens Y) : pre g (pre k U) = pre h (pre f U) :=
  le_antisymm (inc sq U) (back sq U)

include sq in
theorem ring_back (U : Opens Y) (a : Coeff S U) :
    ρ R' (back sq U) (pull τ (pre k U) (pull κ U a)) =
      pull η (pre f U) (pull σ U a) := by
  rw [← sq.scalars,Transfer.rr,ρ_id]
end Oka.Grauert.BaseSquare
