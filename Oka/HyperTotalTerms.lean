module

public import Oka.HyperFiniteAdditive
public import Mathlib.Algebra.Homology.TotalComplex

/-! The term of the mathlib total complex is the coproduct on the active part of the diagonal. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 147000
universe v u
variable {D : Type u} [Category.{v} D] [Abelian D]
variable {P : D → Prop} {w : D → ℤ} {A B : D}
open HomologicalComplex₂
variable (K : HomologicalComplex₂ D (.up ℤ) (.up ℤ))
variable [K.HasTotal (.up ℤ)]
variable {F : Finset (ℤ × ℤ)} (z : ∀ x ∉ F, IsZero ((K.X x.1).X x.2))

include z

theorem total_coproduct (n : ℤ) :
    CoproductOn (X := fun x : ℤ × ℤ => (K.X x.1).X x.2)
      (F.filter fun x => x.1 + x.2 = n) (fun x => K.ιTotalOrZero (.up ℤ) x.1 x.2 n) := by
  constructor
  · intro Z f
    refine ⟨K.totalDesc (fun i j _ => f (i,j)),?_⟩
    rintro ⟨i,j⟩ e
    have h : ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (i,j) = n := (Finset.mem_filter.mp e).2
    exact (congrArg (· ≫ _) (K.ιTotalOrZero_eq _ i j n h)).trans (K.ι_totalDesc _ i j h)
  · intro Z f g e
    apply total.hom_ext
    intro i j h
    by_cases b : (i,j) ∈ F
    · have l := e (i,j) (Finset.mem_filter.mpr ⟨b,h⟩)
      simpa only [K.ιTotalOrZero_eq _ i j n h] using l
    · exact (z (i,j) b).eq_of_src _ _

theorem total_zero (n : ℤ) (h : n ∉ F.image (fun x : ℤ × ℤ => x.1 + x.2)) :
    IsZero ((K.total (.up ℤ)).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply total.hom_ext
  intro i j e
  exact (z (i,j) (fun g => h (Finset.mem_image.mpr ⟨(i,j),g,e⟩))).eq_of_src _ _

theorem total_additive (u : AdditiveInvariant P w)
    (t : ∀ i j, P ((K.X i).X j)) (n : ℤ) :
    P ((K.total (.up ℤ)).X n) ∧
      w ((K.total (.up ℤ)).X n) = ∑ x ∈ (F.filter fun x => x.1 + x.2 = n), w ((K.X x.1).X x.2) :=
  u.sum (total_coproduct K z n) (fun _ _ => t _ _)
end Oka.Grauert.Hyper.Numeric
