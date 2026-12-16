module

public import ANNS.ChapterII.LocalDRCycle
public import ANNS.ChapterII.LocalDRGlobalCech
public import ANNS.ChapterII.GoodParallelColumns

/-! # ANNS II.3.65, II.3.83 and A.1.5. Positive Čech rows on arbitrary open covers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Descent

open FunctionRegularity SheafModules BundleConnection.Primal
open scoped ContDiff Manifold
variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))

open OrderedCech.Comparison NativeCechForms NativeCechFlat
attribute [local instance] ANNS.ChapterII.sections_additive OrderedCech.has_ext
variable {ι : Type} (U : ι → Opens M)

abbrev Bicomplex (p q : ℕ) := CechSign.C ((forms c hc A).K.X p) U q

def view (p q : ℕ) : Bicomplex c hc A U p q ≃+ Cochain A U p q :=
  AddEquiv.refl _

theorem view_d (p q : ℕ) (z : Bicomplex c hc A U p q) :
    view c hc A U p (q+1) (d (CechSign.ab ((forms c hc A).K.X p)) U q z) =
      coboundary A U p q (view c hc A U p q z) := by
  funext t
  exact (OrderedCech.coboundary_apply _ U q z t).trans
    (coboundary_apply A U p q _ t).symm

theorem view_push (p q : ℕ) (z : Bicomplex c hc A U p q) :
    view c hc A U (p+1) q (CechSign.push U ((forms c hc A).K.d p (p+1)) q z) =
      differential A (c.nativePrimalConnection hc A) U p q (view c hc A U p q z) := by
  rw [Diagram.K_d]
  rfl

theorem rows_exact : CechSign.RowsExact (forms c hc A).K U := by
  intro p q
  suffices H : ∀ z : OrderedCech.Comparison.Hc
      (CechSign.ab ((forms c hc A).K.X p)) U (q+1), z = 0 from
    ⟨fun x y ↦ (H x).trans (H y).symm⟩
  intro z
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  apply (cl_zero_iff a ha).mpr
  have h : coboundary A U p (q+1) (view c hc A U p (q+1) a) = 0 := by
    rw [← view_d,ha,map_zero]
  obtain ⟨b,hb⟩ := (show view c hc A U p (q+1) a ∈ (coboundary A U p q).range by
    rw [row_exact]
    exact h)
  refine ⟨(view c hc A U p q).symm b,(view c hc A U p (q+1)).injective ?_⟩
  rw [view_d,AddEquiv.apply_symm_apply]
  exact hb

variable (hu : iSup U = ⊤)

include hu in
theorem descent {n : ℕ} (z : CechSign.C (flatSheaf c hc A) U (n+1))
    (hz : d (CechSign.ab (flatSheaf c hc A)) U (n+1) z = 0) :
    ∃ s, CechSign.Steps (forms c hc A).K U 0 n
      (CechSign.push U (forms c hc A).ι (n+1) z) n s :=
  CechSign.exists_representative hu
    (smooth_term_acyclic 𝓘(ℝ,E) M ⊤ (forms_resolution c hc A)) (rows_exact c hc A U) z hz

end ANNS.ChapterII.LocalDeRham.Descent
