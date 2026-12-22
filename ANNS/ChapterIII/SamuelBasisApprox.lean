module

public import ANNS.ChapterIII.SamuelBasisLeaders

/-! # ANNS III.2.71–72. Approximation by a choice of shifted generators at the diagram indices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

theorem Axes.source_approx (o : MonomialOrder ι)
    (p : ∀ s ∈ w.diagram o I, ∃ y ∈ I, w.Leading o s y ∧
      w.series y ∈ M ⊔ maximalIdeal A • w.source I) :
    w.source I ≤ approx (maximalIdeal A) M := by
  apply all_approx
  intro d
  apply w.source_le_of_heads o (k := d) le_sup_right
  intro s hs
  obtain ⟨y,hy,h,t⟩ := p s hs
  exact ⟨y,hy,h,Submodule.mem_sup_left t⟩

theorem Axes.source_approx_shifts (o : MonomialOrder ι)
    (p : ∀ s ∈ w.diagram o I, ∃ (t u : Multiset ι) (a : A),
      a ∈ I ∧ w.Leading o t a ∧ s = t+u ∧
      push u (w.series a) ∈ M ⊔ maximalIdeal A • w.source I) :
    w.source I ≤ approx (maximalIdeal A) M := by
  apply w.source_approx o
  intro s hs
  obtain ⟨t,u,a,ha,h,rfl,b⟩ := p s hs
  refine ⟨_,Ideal.mul_mem_left _ _ ha,w.leading_times h u,?_⟩
  exact (Submodule.sub_mem_iff_left _ b).mp (Submodule.mem_sup_right (w.series_times ha u))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
