module

public import ANNS.Riemann.ConeTriangle
public import ANNS.Riemann.BandDisc
public import ANNS.Riemann.DiscIncidence

/-! # Coning the boundary arcs of a disc domain

Choose one parametrization per domain, shared by all its panels. Inside
the domain two panels can meet only at equal radii. For distinct domains
of a regular open cover an intersection can only occur on both rims.
-/

@[expose] public section
noncomputable section
open Set Metric Function

namespace ANNS.Riemann
open ConeTriangle

variable {X : Type*} [TopologicalSpace X] {V W : Set X}

namespace IsDiscDomain

variable (hV : IsDiscDomain V)

/-- All arcs bounding one domain use the same disc parametrization. -/
def discHomeo : Disc ≃ₜ closure V := hV.2.2.choose

theorem discHomeo_mem_iff (z : Disc) :
    (hV.discHomeo z).val ∈ V ↔ ‖z.val‖ < 1 := by
  simpa only [discHomeo, mem_ball, dist_zero_right] using hV.2.2.choose_spec z

theorem discHomeo_frontier_iff (z : Disc) :
    (hV.discHomeo z).val ∈ frontier V ↔ ‖z.val‖ = 1 := by
  rw [hV.1.frontier_eq, mem_sdiff, hV.discHomeo_mem_iff]
  have hz : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
  exact ⟨fun h => le_antisymm hz (le_of_not_gt h.2),
    fun e => ⟨(hV.discHomeo z).property, not_lt_of_ge e.ge⟩⟩

variable (γ : unitInterval → X) (hγ : ∀ t, γ t ∈ frontier V)

/-- Pull back the prescribed boundary parametrization without reordering its endpoints. -/
def discArc (t : unitInterval) : ℂ :=
  (hV.discHomeo.symm ⟨γ t, frontier_subset_closure (hγ t)⟩).val

theorem norm_discArc (t : unitInterval) : ‖hV.discArc γ hγ t‖ = 1 := by
  apply (hV.discHomeo_frontier_iff (hV.discHomeo.symm
    ⟨γ t, frontier_subset_closure (hγ t)⟩)).mp
  rw [hV.discHomeo.apply_symm_apply]
  exact hγ t

theorem continuous_discArc (hc : Continuous γ) : Continuous (hV.discArc γ hγ) :=
  continuous_subtypeVal.comp (hV.discHomeo.symm.continuous.comp (hc.subtype_mk _))

theorem discArc_eq_iff (δ : unitInterval → X) (hδ : ∀ t, δ t ∈ frontier V)
    (s t : unitInterval) : hV.discArc γ hγ s = hV.discArc δ hδ t ↔ γ s = δ t := by
  unfold discArc
  rw [← Subtype.ext_iff, hV.discHomeo.symm.injective.eq_iff, Subtype.ext_iff]

theorem discArc_injective (hi : Injective γ) : Injective (hV.discArc γ hγ) :=
  fun s t e => hi ((hV.discArc_eq_iff γ hγ γ hγ s t).mp e)

/-- A triangular panel in the original space, with base the specified arc. -/
def discCone (w : Triangle) : X :=
  (hV.discHomeo (cone (hV.discArc γ hγ) (hV.norm_discArc γ hγ) w)).val

theorem continuous_discCone (hc : Continuous γ) : Continuous (hV.discCone γ hγ) :=
  continuous_subtypeVal.comp (hV.discHomeo.continuous.comp
    (continuous_cone _ _ (hV.continuous_discArc γ hγ hc)))

theorem discCone_injective (hi : Injective γ) : Injective (hV.discCone γ hγ) :=
  Subtype.val_injective.comp (hV.discHomeo.injective.comp
    (cone_injective _ _ (hV.discArc_injective γ hγ hi)))

theorem discCone_mem_closure (w : Triangle) : hV.discCone γ hγ w ∈ closure V :=
  (hV.discHomeo (cone (hV.discArc γ hγ) (hV.norm_discArc γ hγ) w)).property

theorem discCone_mem_frontier_iff (w : Triangle) :
    hV.discCone γ hγ w ∈ frontier V ↔ radius w = 1 := by
  rw [discCone, hV.discHomeo_frontier_iff, norm_cone]

theorem discCone_rim (w : Triangle) (hw : radius w = 1) :
    hV.discCone γ hγ w = γ (angle w) := by
  have he : cone (hV.discArc γ hγ) (hV.norm_discArc γ hγ) w =
      hV.discHomeo.symm ⟨γ (angle w), frontier_subset_closure (hγ _)⟩ := by
    apply Subtype.ext
    rw [cone_val, hw, one_smul]
    rfl
  rw [discCone, he, hV.discHomeo.apply_symm_apply]

@[simp] theorem discCone_base (t : unitInterval) :
    hV.discCone γ hγ (panel 1 t) = γ t := by
  rw [hV.discCone_rim γ hγ _ (by rw [radius_panel]; rfl),
    angle_panel 1 t (show (1 : ℝ) ≠ 0 from one_ne_zero)]

theorem discCone_eq_iff (δ : unitInterval → X) (hδ : ∀ t, δ t ∈ frontier V)
    (w z : Triangle) :
    hV.discCone γ hγ w = hV.discCone δ hδ z ↔
    radius w = radius z ∧ (radius w ≠ 0 → γ (angle w) = δ (angle z)) := by
  unfold discCone
  rw [← Subtype.ext_iff, hV.discHomeo.injective.eq_iff, cone_eq_iff,
    hV.discArc_eq_iff, or_iff_not_imp_left]

/-- A cover of the frontier by arcs induces a cover of the whole closed face. -/
theorem discCone_cover {I : Type*} (arcs : I → unitInterval → X)
    (ha : ∀ i t, arcs i t ∈ frontier V)
    (hc : ∀ x ∈ frontier V, ∃ i t, arcs i t = x) (x : X) (hx : x ∈ closure V) :
    ∃ i w, hV.discCone (arcs i) (ha i) w = x := by
  have hcircle : ∀ u : ℂ, ‖u‖ = 1 → ∃ i t, hV.discArc (arcs i) (ha i) t = u := by
    intro u hu
    let z : Disc := ⟨u, by rw [mem_closedBall, dist_zero_right, hu]⟩
    obtain ⟨i, t, ht⟩ := hc _ ((hV.discHomeo_frontier_iff z).mpr hu)
    have he : (⟨arcs i t, frontier_subset_closure (ha i t)⟩ : closure V) =
        hV.discHomeo z := Subtype.ext ht
    exact ⟨i, t, congrArg Subtype.val (hV.discHomeo.symm_apply_eq.mpr he)⟩
  obtain ⟨i, w, he⟩ := cover_disc (fun i => hV.discArc (arcs i) (ha i))
    (fun i => hV.norm_discArc (arcs i) (ha i)) hcircle (hV.discHomeo.symm ⟨x, hx⟩)
  exact ⟨i, w, congrArg Subtype.val (hV.discHomeo.eq_symm_apply.mp he)⟩

end IsDiscDomain

/-- Equality of two points in sectors of a regular open cover is detected
by the common radius, the face except on its rim, and the boundary point
except at its center. -/
theorem RegularOpenCover.discCone_eq_iff {U : Set (Set X)} (C : RegularOpenCover U)
    (hVU : V ∈ U) (hWU : W ∈ U) (hV : IsDiscDomain V) (hW : IsDiscDomain W)
    (γ δ : unitInterval → X) (hγ : ∀ t, γ t ∈ frontier V) (hδ : ∀ t, δ t ∈ frontier W)
    (w z : Triangle) :
    hV.discCone γ hγ w = hW.discCone δ hδ z ↔
      radius w = radius z ∧ (radius w ≠ 1 → V = W) ∧
      (radius w ≠ 0 → γ (angle w) = δ (angle z)) := by
  by_cases h : V = W
  · subst W
    simpa only [imp_true_iff, true_and] using hV.discCone_eq_iff γ hγ δ hδ w z
  constructor
  · intro he
    have hm : hV.discCone γ hγ w ∈ frontier V ∩ frontier W := by
      rw [← C.closure_inter_closure hVU hWU h]
      exact ⟨hV.discCone_mem_closure γ hγ w, he.symm ▸ hW.discCone_mem_closure δ hδ z⟩
    have hw := (hV.discCone_mem_frontier_iff γ hγ w).mp hm.1
    have hz := (hW.discCone_mem_frontier_iff δ hδ z).mp (he ▸ hm.2)
    rw [hV.discCone_rim γ hγ w hw, hW.discCone_rim δ hδ z hz] at he
    exact ⟨hw.trans hz.symm, fun hn => (hn hw).elim, fun _ => he⟩
  · rintro ⟨hr, hv, he⟩
    have hw : radius w = 1 := by_contra fun hn => h (hv hn)
    have hz := hr.symm.trans hw
    rw [hV.discCone_rim γ hγ w hw, hW.discCone_rim δ hδ z hz]
    exact he (hw ▸ one_ne_zero)

end ANNS.Riemann
