module

public import ANNSUedaBridge.AmbientDiskLargest

/-! # ANNS III.3.10. Inclusion of the images detects the order of the normalized radii. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SiegelDisc
open Schroeder ANNS.ChapterIII.SmallCycles
open scoped ENNReal NNReal
variable {μ x y z : ℂ} {f g h k : ℂ → ℂ} {p q : Series} {U V : Set ℂ}
  {r s : ℝ} {R S : ℝ≥0∞} {n : ℕ}
theorem Chart.overlap (w : Chart f μ U h R) (v : Chart f μ U g S) (a : Ambient f μ U)
    (l : R ≤ S) : EqOn h g (eball 0 R) := by
  obtain ⟨_,k⟩ := a.hol _ a.origin
  exact eqOn w.hol (v.hol.mono (eball_subset_eball l))
    (Schroeder.unique k a.zero a.first a.nonresonant w.linear v.linear)

theorem Chart.subset_iff (w : Chart f μ U h R) (v : Chart f μ U g S) (a : Ambient f μ U) :
    region h R ⊆ region g S ↔ R ≤ S := by
  constructor
  · intro t
    by_contra! e
    obtain ⟨r,b,j,k⟩ := ENNReal.lt_iff_exists_real_btwn.mp e
    have h₁ : (r:ℂ) ∈ eball (0:ℂ) R := mem_iff.mpr (by
      rwa [Complex.norm_real,Real.norm_of_nonneg b])
    obtain ⟨x,hx,hg⟩ := t (show h (r:ℂ) ∈ region h R from ⟨_,h₁,rfl⟩)
    have z := w.inj a (eball_subset_eball e.le hx) h₁ ((v.overlap w a e.le hx).symm.trans hg)
    subst x
    rw [mem_iff,Complex.norm_real,Real.norm_of_nonneg b] at hx
    exact j.asymm hx
  rintro l _ ⟨x,hx,rfl⟩
  exact ⟨x,eball_subset_eball l hx,(w.overlap v a l hx).symm⟩

theorem largest_iff (w : Chart f μ U h R) (a : Ambient f μ U) :
    Largest f μ U h R ↔ R = extent f μ U := by
  constructor
  · intro p
    refine le_antisymm w.le (sSup_le ?_)
    rintro _ ⟨_,u⟩
    exact (u.subset_iff w a).mp (p.contains u)
  intro t
  exact ⟨w,fun {_ _} u => (u.subset_iff w a).mpr (u.le.trans_eq t.symm)⟩
end SiegelDisc
end
end ANNS.ChapterIII.Dynamics
