module

public import Oka.FibreDimensionModificationCodim
public import Oka.NormalizeExceptional

/-! A modification is an isomorphism in codimension one on the normal locus of its target. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

open Normalize

variable (u : IsModification f.hol)
include u

theorem iso_iff_no_jump (t : NormalAt Y.A y) :
    IsoNear f.hol y ↔ y ∉ jump f 1 := by
  have e := finite_over_iff (analytic_univ X.A) (proper_univ u.proper) y
  rw [univ_inter,jump_univ] at e
  exact (u.iso_iff_finite t).trans e

theorem exceptional_codim (t : NormalAt Y.A y) (v : ¬ IsoNear f.hol y) :
    localDim Y.A {z | ¬ IsoNear f.hol z} y + 2 ≤ localDim Y.A univ y := by
  have k := mod_jump u (q := 1) zero_lt_one
    (show y ∈ jump f 1 from Classical.byContradiction fun n => v ((iso_iff_no_jump u t).mpr n))
  have l : localDim Y.A {z | ¬ IsoNear f.hol z} y ≤ localDim Y.A (jump f 1) y := by
    apply localDim_mono
    filter_upwards [(normal_open Y.atlas).eventually_mem t] with z hz w
    exact Classical.byContradiction fun n => w ((iso_iff_no_jump u hz).mpr n)
  rw [Nat.cast_one,add_assoc,one_add_one_eq_two] at k
  exact (add_le_add_left l 2).trans k

theorem iso_dim_one (t : NormalAt Y.A y) (v : localDim Y.A univ y ≤ 1) : IsoNear f.hol y := by
  by_contra e
  have w := (exceptional_codim u t e).trans v
  obtain ⟨n,k⟩ := localDim_finite Y.atlas (show y ∈ {z | ¬ IsoNear f.hol z} from e)
  rw [k,← Nat.cast_ofNat (R := WithBot ℕ∞) (n := 2),← Nat.cast_add,
    ← Nat.cast_one (R := WithBot ℕ∞),Nat.cast_le] at w
  change n + 2 ≤ 1 at w
  omega
end Oka.Grauert.AnalyticSpace.FibreDimension
