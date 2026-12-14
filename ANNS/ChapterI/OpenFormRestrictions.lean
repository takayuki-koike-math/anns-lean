module

public import ANNS.ChapterI.OpenEuclideanForms

/-! # Restrictions and gluing of actual smooth forms

The first two positions of the ordinary Mayer-Vietoris sequence are exact.
Restriction commutes with the actual exterior derivative in every degree.
-/

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function TopologicalSpace
open scoped ContDiff Topology

namespace ANNS.OpenFormRestriction
open OpenEuclideanForms

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  (U V W : Opens E) {p : ℕ}

def restriction (h : U ≤ V) : Space (F := F) V p →ₗ[ℂ] Space (F := F) U p where
  toFun η := pack U (η : E → _) ((smooth V η).mono h)
  map_add' η θ := by
    apply ext_of_eqOn U
    intro x hx
    simp only [pack_apply_mem U _ _ hx,Submodule.coe_add,Pi.add_apply]
  map_smul' c η := by
    apply ext_of_eqOn U
    intro x hx
    simp only [pack_apply_mem U _ _ hx,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply]

theorem restriction_apply (h : U ≤ V) (η : Space (F := F) V p) {x : E} (hx : x ∈ U) :
    restriction U V h η x=η x := pack_apply_mem U _ ((smooth V η).mono h) hx

theorem restriction_eventuallyEq (h : U ≤ V) (η : Space (F := F) V p)
    {x : E} (hx : x ∈ U) : (restriction U V h η : E → _)=ᶠ[𝓝 x] (η : E → _) :=
  pack_eventuallyEq U _ ((smooth V η).mono h) hx

theorem restriction_d (h : U ≤ V) (η : Space (F := F) V p) :
    d U (restriction U V h η)=restriction U V h (d V η) := by
  apply ext_of_eqOn U
  intro x hx
  rw [d_apply_mem U _ hx,(restriction_eventuallyEq U V h η hx).extDeriv_eq,
    restriction_apply U V h _ hx,d_apply_mem V _ (h hx)]

theorem restriction_self (η : Space (F := F) U p) : restriction U U le_rfl η=η := by
  apply ext_of_eqOn U
  intro x hx
  exact restriction_apply U U le_rfl η hx

theorem restriction_comp (hUV : U ≤ V) (hVW : V ≤ W) (η : Space (F := F) W p) :
    restriction U V hUV (restriction V W hVW η)=restriction U W (hUV.trans hVW) η := by
  apply ext_of_eqOn U
  intro x hx
  rw [restriction_apply U V hUV _ hx,restriction_apply V W hVW η (hUV hx),
    restriction_apply U W _ η hx]

omit W in
def diagonal (p : ℕ) : Space (F := F) (U ⊔ V) p →ₗ[ℂ]
    Space (F := F) U p × Space (F := F) V p :=
  (restriction U (U ⊔ V) le_sup_left).prod (restriction V (U ⊔ V) le_sup_right)

omit W in
def difference (p : ℕ) : (Space (F := F) U p × Space (F := F) V p) →ₗ[ℂ]
    Space (F := F) (U ⊓ V) p :=
  (restriction (U ⊓ V) U inf_le_left).comp (LinearMap.fst ℂ _ _)-
    (restriction (U ⊓ V) V inf_le_right).comp (LinearMap.snd ℂ _ _)

theorem difference_apply (η : Space (F := F) U p × Space (F := F) V p)
    {x : E} (hx : x ∈ U ⊓ V) : difference U V p η x=η.1 x-η.2 x := by
  change restriction (U ⊓ V) U inf_le_left η.1 x-restriction (U ⊓ V) V inf_le_right η.2 x=_
  rw [restriction_apply (U ⊓ V) U _ _ hx,restriction_apply (U ⊓ V) V _ _ hx]

theorem diagonal_injective (p : ℕ) : Injective (diagonal (F := F) U V p) := by
  intro η θ he
  apply ext_of_eqOn (U ⊔ V)
  intro x hx
  rcases hx with hx | hx
  · have h := congrArg (fun z : Space (F := F) U p × Space (F := F) V p ↦ z.1 x) he
    change restriction U (U ⊔ V) le_sup_left η x=restriction U (U ⊔ V) le_sup_left θ x at h
    simpa only [restriction_apply U (U ⊔ V) _ _ hx] using h
  · have h := congrArg (fun z : Space (F := F) U p × Space (F := F) V p ↦ z.2 x) he
    change restriction V (U ⊔ V) le_sup_right η x=restriction V (U ⊔ V) le_sup_right θ x at h
    simpa only [restriction_apply V (U ⊔ V) _ _ hx] using h

theorem difference_diagonal (p : ℕ) (η : Space (F := F) (U ⊔ V) p) :
    difference U V p (diagonal U V p η)=0 := by
  apply ext_of_eqOn (U ⊓ V)
  intro x hx
  rw [difference_apply U V _ hx]
  change restriction U (U ⊔ V) le_sup_left η x-restriction V (U ⊔ V) le_sup_right η x=0
  rw [restriction_apply U (U ⊔ V) _ _ hx.1,restriction_apply V (U ⊔ V) _ _ hx.2,sub_self]

def glued (η : Space (F := F) U p) (θ : Space (F := F) V p)
    (h : EqOn (η : E → _) θ ((U : Set E) ∩ V)) : Space (F := F) (U ⊔ V) p := by
  classical
  let f : E → E [⋀^Fin p]→L[ℝ] F := fun x ↦ if x ∈ U then η x else θ x
  have hU : ContDiffOn ℝ ∞ f U := (smooth U η).congr (fun _ hx ↦ ite_eq_left hx)
  have hV : ContDiffOn ℝ ∞ f V := (smooth V θ).congr (by
    intro x hx
    dsimp [f]
    by_cases hxU : x ∈ U
    · rw [ite_eq_left hxU,h ⟨hxU,hx⟩]
    · rw [ite_eq_right hxU])
  exact pack (U ⊔ V) f (hU.union_of_isOpen hV U.isOpen V.isOpen)

theorem glued_apply_left (η : Space (F := F) U p) (θ : Space (F := F) V p)
    (h : EqOn (η : E → _) θ ((U : Set E) ∩ V)) {x : E} (hx : x ∈ U) :
    glued U V η θ h x=η x := by
  classical
  rw [glued,pack_apply_mem (U ⊔ V) _ _ (Or.inl hx),ite_eq_left hx]

theorem glued_apply_right (η : Space (F := F) U p) (θ : Space (F := F) V p)
    (h : EqOn (η : E → _) θ ((U : Set E) ∩ V)) {x : E} (hx : x ∈ V) :
    glued U V η θ h x=θ x := by
  classical
  rw [glued,pack_apply_mem (U ⊔ V) _ _ (Or.inr hx)]
  by_cases hxU : x ∈ U
  · rw [ite_eq_left hxU,h ⟨hxU,hx⟩]
  · rw [ite_eq_right hxU]

theorem range_diagonal (p : ℕ) : (diagonal (F := F) U V p).range=(difference (F := F) U V p).ker := by
  ext z
  constructor
  · rintro ⟨η,rfl⟩
    exact difference_diagonal U V p η
  · intro hz
    have he : EqOn (z.1 : E → _) z.2 ((U : Set E) ∩ V) := by
      intro x hx
      have h := congrArg (fun η : Space (F := F) (U ⊓ V) p ↦ η x) hz
      rw [difference_apply U V _ hx,OpenEuclideanForms.zero_apply] at h
      exact sub_eq_zero.mp h
    refine ⟨glued U V z.1 z.2 he,?_⟩
    apply Prod.ext
    · apply ext_of_eqOn U
      intro x hx
      change restriction U (U ⊔ V) le_sup_left _ x=z.1 x
      rw [restriction_apply U (U ⊔ V) _ _ hx,glued_apply_left U V _ _ _ hx]
    · apply ext_of_eqOn V
      intro x hx
      change restriction V (U ⊔ V) le_sup_right _ x=z.2 x
      rw [restriction_apply V (U ⊔ V) _ _ hx,glued_apply_right U V _ _ _ hx]

end ANNS.OpenFormRestriction
