module

public import ANNS.ChapterIII.SurfaceIsolatedInduction

/-! # ANNS III.2.71–72. Extending a linear equation to a generating pair -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open scoped ENat
open IsLocalRing
variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {β : ℂ →+* B}
    {f : A →+* B} {x y a b z : A} {s t w : B} {m n k : ℕ}
variable [IsLocalRing A] [IsLocalRing B]

theorem complete_one (hg : maximalIdeal A = Ideal.span {x,y})
    (ha : a ∈ maximalIdeal A) (hn : a ∉ maximalIdeal A ^ 2) :
    ∃ b, maximalIdeal A = Ideal.span {a,b} := by
  have hx : x ∈ maximalIdeal A := by rw [hg]; exact Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal A := by rw [hg]; exact Ideal.subset_span (by simp)
  obtain ⟨c,d,h⟩ := Ideal.mem_span_pair.mp (hg.le ha)
  have aux {r t u v : A} (ht : t ∈ maximalIdeal A) (hu : IsUnit u)
      (he : u*r + v*t = a) (hg' : maximalIdeal A = Ideal.span {r,t}) :
      maximalIdeal A = Ideal.span {a,t} := by
    apply le_antisymm
    · have hm : u*r ∈ Ideal.span {a,t} := by
        rw [eq_sub_of_add_eq he]
        exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      rw [hg',Ideal.span_insert]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr
        (cancel_unit hu (by rwa [mul_comm])))
        ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (by simp)))
    rw [Ideal.span_insert]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
      ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  by_cases hc : IsUnit c
  · exact ⟨y,aux hy hc h hg⟩
  have hd : IsUnit d := by
    by_contra hd
    apply hn
    rw [← h,pow_two]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul (show c ∈ maximalIdeal A from hc) hx)
      (Ideal.mul_mem_mul (show d ∈ maximalIdeal A from hd) hy)
  exact ⟨x,aux hx hd ((add_comm _ _).trans h) (by rwa [Set.pair_comm])⟩

theorem derivative_mem (D : FieldDer α) (hg : maximalIdeal A = Ideal.span {x,y})
    (hx : D x ∈ maximalIdeal A) (hy : D y ∈ maximalIdeal A)
    (ha : a ∈ maximalIdeal A) : D a ∈ maximalIdeal A := by
  have h₁ : x ∈ maximalIdeal A := hg.ge (Ideal.subset_span (by simp))
  have h₂ : y ∈ maximalIdeal A := hg.ge (Ideal.subset_span (by simp))
  obtain ⟨c,d,he⟩ := Ideal.mem_span_pair.mp (hg.le ha)
  rw [← he,D.add,D.mul,D.mul]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx)
    (Ideal.mul_mem_right _ _ h₁)) (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
    (Ideal.mul_mem_right _ _ h₂))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent.Curve
