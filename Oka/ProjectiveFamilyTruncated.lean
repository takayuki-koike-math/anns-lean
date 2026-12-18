module

public import Oka.ProjectiveFamilyFormal
public import Oka.TruncatedDefects

/-! Nonregular thickenings with equal nonzero kernel and cokernel at every smaller positive order. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace
variable (b : Base) (D : Set Sphere) {p : Base} {U V : Opens Total}


open FormalFibre Truncation

abbrev trunc (r : ℕ) := term family (J b D) (plane.parameter b) r

abbrev specialization (N : SheafOfModules.{0} A.R) (n : ℕ) :=
  change family N (plane.parameter b) 0 plane.atlas.scalars b totalAtlas (plane.only b) n

abbrev loss (N : SheafOfModules.{0} A.R) (n : ℕ) :=
  kernelDim family N (plane.parameter b) 0 plane.atlas.scalars b totalAtlas (plane.only b) n

abbrev missing (N : SheafOfModules.{0} A.R) (n : ℕ) :=
  cokernelDim family N (plane.parameter b) 0 plane.atlas.scalars b totalAtlas (plane.only b) n

theorem trunc_defects (hd : D.Finite) (he : D.Nonempty) {r n : ℕ} (hn : 0 < n) (hl : n < r) :
    loss b (trunc b D r) n = D.ncard - 1 ∧ missing b (trunc b D r) n = D.ncard - 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  obtain ⟨k,hr⟩ : ∃ k, r = k+1+(m+1) := ⟨r-(m+1)-1,by omega⟩
  subst r
  have e := defects family (J b D) _ plane.atlas.scalars b totalAtlas (plane.only b)
    plane.atlas (supported_J b D) (coherent_J b D hd) (regular_J b D b)
    (by ext; rfl) (k+1) (m+1)
  have h1 : Module.finrank ℂ ↥(level family (J b D) (plane.parameter b) 0 plane.atlas.scalars b
      (m+1)) = (m+1) + (D.ncard - 1) :=
    (thick_zero b D hd he b m).trans (by rw [ite_eq_left rfl])
  have h2 : transitionRank family (J b D) (plane.parameter b) 0 plane.atlas.scalars b
      (k+1) (m+1) = m+1 := restriction_zero b D hd he b k (m+1)
  rw [h1,h2,Nat.add_sub_cancel_left] at e
  exact e

theorem trunc_iso (r : ℕ) {n : ℕ} (hn : r ≤ n) :
    Function.Bijective (specialization b (trunc b D r) n) :=
  change_bijective family (trunc b D r) _ 0 plane.atlas.scalars b totalAtlas (plane.only b)
    (Parameter.quotient_killed _ _ _) hn

theorem trunc_coherent (hd : D.Finite) (r : ℕ) : Coherent A.R (trunc b D r) :=
  Parameter.fibre_coherent family (J b D) _ (coherent_J b D hd)

theorem trunc_support (r : ℕ) : ProperSupport π (trunc b D r) :=
  (supported_J b D).mono (Parameter.fibre_support family _ _)

end Oka.Grauert.ProjectiveFamily
