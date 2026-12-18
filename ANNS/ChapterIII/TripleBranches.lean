module

public import ANNS.ChapterIII.StrictPull
public import ANNS.ChapterIII.BiholomorphicGerm

/-! # ANNS III.2.92. A local inverse of a power, with its specified branch. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.TriplePoint

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical


open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic Strict

variable {z x y v : H 2} {t r δ : ℝ}

open ComplexGeometry

theorem branch {a : ℂ} (ha : a ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (a^k) ∧
      (∀ᶠ w in 𝓝 a, g (w^k) = w) ∧ ∀ᶠ u in 𝓝 (a^k), (g u)^k = u := by
  have hn : (k:ℂ) * a ^ (k-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hk.ne') (pow_ne_zero _ ha)
  have he := (hasStrictDerivAt_pow k a).hasStrictFDerivAt_equiv hn
  have hb : Function.Bijective (fderiv ℂ (fun w : ℂ ↦ w^k) a) := by
    rw [he.hasFDerivAt.fderiv]
    exact (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn)).bijective
  obtain ⟨g,D,E,hd,hy,_,_,h⟩ := Biholomorphic.local_inverse
    (analyticAt_id.pow k) hb univ_mem univ_mem
  exact ⟨g,h.backward _ hy,(h.source.eventually_mem hd).mono fun _ hx ↦ h.left hx,
    (h.target.eventually_mem hy).mono fun _ hx ↦ h.right hx⟩

theorem root_eight {a : ℂ} (ha : a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ u in 𝓝 a, (g u)^8 = u := by
  obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 8)
  obtain ⟨g,hg,_,hg'⟩ := branch (show b ≠ 0 from fun h ↦ ha (by simp [h])) (by decide : 0 < 8)
  exact ⟨g,hg,hg'⟩

end ANNS.ChapterIII.Plurisubharmonic.TriplePoint
