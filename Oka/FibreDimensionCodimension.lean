module

public import Oka.FibreDimensionGenericFinite
public import Oka.FibreDimensionExcessSupport

/-! Codimension at least q+1 for jumps and the q-th higher direct image of a generically finite proper map. -/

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

variable (a : AnalyticSubset X.A E) (h : IsProperMap (fun x : E => f.base x.val))
  (b : GenericallyFinite f E) (l : 0 < q)
include a h b l

theorem jump_codim (hy : y ∈ jumpOn f E q) :
    localDim Y.A (jumpOn f E q) y + q + 1 ≤ localDim Y.A (f.base '' E) y := by
  have c := AnalyticSets.inter a (analytic_preimage f.hol (jumpOn_analytic f a h q))
  have e := jump_inter f E (jumpOn f E q) q
  rw [inter_self] at e
  obtain ⟨x,hx,r,k⟩ := local_jump_realized c (proper_subset h c.closed inter_subset_left)
    (show y ∈ jumpOn f (E ∩ f.base ⁻¹' jumpOn f E q) q by rwa [e])
  rw [e] at k
  have v := drop_dense X.atlas a c inter_subset_left (b.dense_diff a h l) hx.1
  have w := dense_le a h b (fun _ u => u) hx.1.1
  rw [r] at w
  exact ((add_le_add_left k 1).trans v).trans w

theorem higher_codim {M : SheafOfModules.{0} X.R}
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E)
    (hy : y ∈ moduleSupport ((image f q).obj M)) :
    localDim Y.A (moduleSupport ((image f q).obj M)) y + q + 1 ≤
      localDim Y.A (f.base '' E) y := by
  have s := support_in h m i q
  have e := localDim_mono Y.A (p := y) (Eventually.of_forall fun _ v => s v)
  exact (add_le_add_left (add_le_add_left e _) _).trans (jump_codim a h b l (s hy))

theorem lower_at_jump (hy : y ∈ jumpOn f E q) :
    ((q+1 : ℕ) : WithBot ℕ∞) ≤ localDim Y.A (f.base '' E) y := by
  obtain ⟨n,e⟩ := localDim_finite Y.atlas hy
  have v := jump_codim a h b l hy
  rw [e,← Nat.cast_add,← Nat.cast_one (R := WithBot ℕ∞),← Nat.cast_add] at v
  exact (Nat.cast_le.mpr (show q+1 ≤ n+q+1 by omega)).trans v
end Oka.Grauert.AnalyticSpace.FibreDimension
