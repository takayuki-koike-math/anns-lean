module

public import Oka.FibreDimensionCountable
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-! An open set of tuples has a nonempty open slice away from any countable set of first coordinates. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 620000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
open scoped ENat
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

theorem dense_avoid {S : Set ℂ} (c : S.Countable) : Dense Sᶜ := by
  let := c.to_subtype
  have d : Dense (⋂ t : S, ({t.val} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun t => dense_compl_singleton t.val)
  apply d.mono
  intro z hz h
  have b : z ∈ ({(⟨z,h⟩ : S).val} : Set ℂ)ᶜ := mem_iInter.mp hz (⟨z,h⟩ : S)
  exact b rfl

theorem open_slice {S : Set ℂ} (c : S.Countable) {U : Set (Fin (m+1) → ℂ)}
    (o : IsOpen U) (h : U.Nonempty) :
    ∃ t ∉ S, ∃ V : Set (Fin m → ℂ), IsOpen V ∧ V.Nonempty ∧
      ∀ v ∈ V, ∃ w ∈ U, w 0 = t ∧ ∀ j, w j.succ = v j := by
  obtain ⟨t,⟨w,l,rfl⟩,u⟩ := (dense_avoid c).inter_open_nonempty _
    (isOpenMap_eval 0 U o) (h.image (Function.eval 0))
  let i := fun v : Fin m → ℂ => Fin.cons (α := fun _ : Fin (m+1) => ℂ) (w 0) v
  have b : Continuous i := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => simpa only [i,Fin.cons_zero] using (continuous_const (y := w 0) :
        Continuous (fun _ : Fin m → ℂ => w 0))
    | succ j => simpa only [i,Fin.cons_succ] using (continuous_apply j :
        Continuous (fun v : Fin m → ℂ => v j))
  refine ⟨w 0,u,i ⁻¹' U,o.preimage b,⟨Fin.tail w,?_⟩,?_⟩
  · change Fin.cons (w 0) (Fin.tail w) ∈ U
    rwa [Fin.cons_self_tail]
  intro v hv
  exact ⟨i v,hv,Fin.cons_zero _ _,Fin.cons_succ _ _⟩

theorem meagre_of_sigmaCompact {T : Type} [TopologicalSpace T] [T2Space T] {S : Set T}
    (a : IsSigmaCompact S) (b : interior S = ∅) : IsMeagre S := by
  obtain ⟨K,k,rfl⟩ := a
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [(k n).isClosed.isNowhereDense_iff]
  exact eq_empty_of_subset_empty (b ▸ interior_mono (subset_iUnion K n))
end Oka.Grauert.AnalyticSpace.FibreDimension
