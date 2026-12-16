module

public import ANNS.ChapterII.LocalDROpenIndependent
public import ANNS.ChapterII.LocalDRForgetCurrents

/-! # ANNS II.3.65, II.3.73. The canonical LF identifications and the cohomology maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules NativeFixedIntegration
open scoped ContDiff Manifold
variable {J B : Type} {M : TopCat.{0}} {n : ℕ} [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Group B] [TopologicalSpace B] {r : ℕ} [DistribMulAction B (Fin r → ℂ)]
    [SMulCommClass B ℂ (Fin r → ℂ)] [ContinuousSMul B (Fin r → ℂ)]
    (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := Fin n → ℝ)
      (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (O : OrientedAtlasIntegral.OrientedCover A.chart) (K : CompactExhaustion M)

variable (L N : CompactExhaustion M)

theorem ordinaryCurrent_independent (q : ℕ) :
    ordinaryCurrent c hc A O K q = ordinaryCurrent c hc A O L q := by
  have compare (f g : (forms c hc A).Morphism (currents c hc A))
      (hf : LocalResolution (Coeff M) (localToSmooth 𝓘(ℝ,Fin n → ℝ) M ⊤)
        (currents c hc A).K f.aug)
      (hg : LocalResolution (Coeff M) (localToSmooth 𝓘(ℝ,Fin n → ℝ) M ⊤)
        (currents c hc A).K g.aug)
      (e : f = g) :
      (currents c hc A).ordinary hf q = (currents c hc A).ordinary hg q := by
    subst g
    rfl
  exact compare _ _ (currents_resolution c hc A O K) (currents_resolution c hc A O L)
    (integration_independent c hc A O K L)

theorem supportedCurrent_independent (q : ℕ) :
    supportedCurrent c hc A O K q = supportedCurrent c hc A O L q := by
  apply LinearEquiv.ext
  intro x
  rw [supportedCurrent_induced,supportedCurrent_induced,integration_independent c hc A O K L]

/-- Compare the two LF models via the same space of sections over the top open. -/
def changeExhaustion (q : ℕ) :
    Geometric c hc A K q ≃ₗ[ℂ] Geometric c hc A L q :=
  (currentComparison c hc A K q).symm.trans (currentComparison c hc A L q)

theorem changeExhaustion_self (q : ℕ) :
    changeExhaustion c hc A K K q = LinearEquiv.refl ℂ _ := by
  ext x
  exact LinearEquiv.apply_symm_apply _ _

theorem changeExhaustion_trans (q : ℕ) (x : Geometric c hc A K q) :
    changeExhaustion c hc A L N q (changeExhaustion c hc A K L q x) =
      changeExhaustion c hc A K N q x := by
  simp only [changeExhaustion,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

theorem changeExhaustion_forget (q : ℕ) (x : CompactGeometric c hc A q) :
    changeExhaustion c hc A K L q (forgetCurrents c hc A K q x) =
      forgetCurrents c hc A L q x := by
  unfold changeExhaustion forgetCurrents
  rw [LinearEquiv.trans_apply,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  rfl

theorem changeExhaustion_currents (q : ℕ) (x : (H M q).obj (flatSheaf c hc A)) :
    changeExhaustion c hc A K L q (example_3_65_currents c hc A O K q x) =
      example_3_65_currents c hc A O L q x := by
  simp only [changeExhaustion,example_3_65_currents,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,ordinaryCurrent_independent c hc A O K L]

theorem changeExhaustion_formula85 (q : ℕ) (x : FlatPrimalDeRham.Cohomology c hc A q) :
    changeExhaustion c hc A K L q (formula85 c hc A O K q x) =
      formula85 c hc A O L q x :=
  changeExhaustion_currents c hc A O K L q _

end ANNS.ChapterII.LocalDeRham
