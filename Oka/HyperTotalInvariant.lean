module

public import Oka.HyperTotalTerms

/-! An additive invariant of the total complex is the doubly alternating sum over the terms. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 151000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
open HomologicalComplex₂
variable (K : HomologicalComplex₂ D (.up ℤ) (.up ℤ))
variable [K.HasTotal (.up ℤ)]
variable {F : Finset (ℤ × ℤ)} (z : ∀ x ∉ F, IsZero ((K.X x.1).X x.2))

theorem sign_add (i j : ℤ) : sign (i+j) = sign i * sign j := by
  unfold sign
  split_ifs <;> omega

variable (u : AdditiveInvariant P w) (t : ∀ i j, P ((K.X i).X j))
include u t

include z in
theorem total_invariant :
    weightSum sign (fun n => w ((K.total (.up ℤ)).X n)) = ∑ x ∈ F, sign x.1 * sign x.2 * w ((K.X x.1).X x.2) := by
  rw [weightSum_eq sign (F := F.image (fun x : ℤ × ℤ => x.1 + x.2))
    (fun n h => u.vanishes (total_zero K z n h))]
  have b : ∀ x ∈ F, (fun x : ℤ × ℤ => x.1 + x.2) x ∈ F.image (fun x : ℤ × ℤ => x.1 + x.2) :=
    fun x h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to b]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(total_additive K z u t n).2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x h => ?_
  have e : x.1+x.2 = n := (Finset.mem_filter.mp h).2
  rw [← e,sign_add]

theorem box_invariant {I J : Finset ℤ}
    (v : ∀ i j, i ∉ I ∨ j ∉ J → IsZero ((K.X i).X j)) :
    weightSum sign (fun n => w ((K.total (.up ℤ)).X n)) =
      weightSum sign (fun i => weightSum sign (fun j => w ((K.X i).X j))) := by
  have h : ∀ x ∉ I ×ˢ J, IsZero ((K.X x.1).X x.2) := by
    intro x g
    rw [Finset.mem_product] at g
    exact v _ _ (by tauto)
  rw [total_invariant K h u t,Finset.sum_product]
  have z₁ (i : ℤ) (e : i ∉ I) :
      weightSum sign (fun j => w ((K.X i).X j)) = 0 :=
    weightSum_zero sign (fun j => u.vanishes (v i j (.inl e)))
  rw [weightSum_eq sign z₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weightSum_eq sign (F := J) (fun j g => u.vanishes (v i j (.inr g))),Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
end Oka.Grauert.Hyper.Numeric
