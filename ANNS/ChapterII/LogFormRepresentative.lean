module

public import ANNS.ChapterII.LogFormBoundary
public import ANNS.ChapterII.PeriodEdgeExt

/-! # ANNS II.3.84 and Exercise II.2, Appendix p.885. The actual closed scalar representative of the image in Ext. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.Primitive.LogForm

open OrderedCech.TopologicalComparison OrderedCech.Comparison
open NativeCechForms NativeCechFlat NativeIdentityCanonical NativeIdentityFlat
open BundleConnection.Primal
open scoped ContDiff Manifold Topology
attribute [local instance] OrderedCech.has_ext
variable (E : Type) {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {κ : Type} (U : κ → Opens M)
local notation "c₀" => cocycle M 1
local notation "hc₀" => flat M 1
local notation "A₀" => NativeIdentityCanonical.atlas M 1 E
local notation "ht₀" => transitions M 1

open SmoothExponentialSequence ANNS.AlgebraicTopology Bundle
variable (g : C(M,ℂˣ)) (hg : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℂ) ∞ (fun x ↦ (g x).val))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

open ManifoldSimplexCurrents CechPeriod
omit [T2Space M] in
theorem global_representative (hu : iSup U = ⊤) (q : ℕ)
    (a : NonnegativeCohomology.cycles (NativeOpenFlat.d c₀ hc₀ A₀ (ambient U)) q) :
    ∃ w : ManifoldDeRham.cycles D q, scalarForm D w.val = toScalarSection c₀ hc₀ a.val.val ∧
      ManifoldDeRham.classOf D q w = toGlobal E U D hu q
        (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c₀ hc₀ A₀ (ambient U)) q a) := by
  have helper (W : Opens M) (h : W = ⊤)
      (z : NonnegativeCohomology.cycles (NativeOpenFlat.d c₀ hc₀ A₀ W) q) :
      ∃ w : ManifoldDeRham.cycles D q, scalarForm D w.val = toScalarSection c₀ hc₀ z.val.val ∧
        ManifoldDeRham.classOf D q w =
          (show NativeOpenFlat.Cohomology c₀ hc₀ A₀ W q ≃ₗ[ℂ] ManifoldDeRham.Cohomology D q by
            rw [h]
            exact topScalarCohomologyEquiv c₀ hc₀ A₀ ht₀ D q)
          (NonnegativeCohomology.classOf _ (NativeOpenFlat.d_square c₀ hc₀ A₀ W) q z) := by
    subst W
    let y := NonnegativeCohomology.cyclesEquiv (NativeOpenFlat.d c₀ hc₀ A₀ ⊤)
      (FlatPrimalDeRham.d c₀ hc₀ A₀) (Open.globalEquiv A₀)
      (fun _ β ↦ Open.globalEquiv_d A₀ ((c₀).nativePrimalConnection hc₀ A₀) β) q z
    have h : ManifoldDeRham.d D q (scalarFormsEquiv c₀ hc₀ A₀ ht₀ D q y.val) = 0 := by
      rw [← scalarFormsEquiv_d,y.property,map_zero]
    exact ⟨⟨_,h⟩,scalarForm_toScalarForm c₀ hc₀ A₀ ht₀ D y.val,rfl⟩
  exact helper (ambient U) hu a

include hg in
theorem exists_dlog :
    ∃ w : ManifoldDeRham.cycles D 1,
      IsDLog E (fun x ↦ (g x).val) (scalarForm D w.val) ∧
      formsToExt E D 1 (ManifoldDeRham.classOf D 1 w) =
        Sheaf.H.map (coefficient M (fromInteger ℂ 1)) 1 (UnitBoundary.δ g) := by
  obtain ⟨V,hv,a,h,h'⟩ := cech_dlog E g hg D
  obtain ⟨w,hw,e⟩ := global_representative E V D hv 1 a
  refine ⟨w,hw.symm ▸ h,?_⟩
  rw [e]
  exact h'

end ANNS.ChapterII.Primitive.LogForm
