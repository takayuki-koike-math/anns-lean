module

public import ANNS.ChapterI.NativePrimalForms

/-! # I.8.53: genuine bundle-valued forms on open submanifolds

The fibers are the original tangent and coefficient fibers. A local form is
smooth in every actual bundle chart on the open domain, and normalized to
zero outside it. No extension across the boundary is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.BundleConnection.Primal.Open

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)] [FiberBundle (Fin r → ℂ) B]
    [VectorBundle ℂ (Fin r → ℂ) B]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) B) {p : ℕ}

def domain (U : Opens M) (j : A.Index) : Opens E :=
  ⟨(A.chart j).target ∩ (A.chart j).symm ⁻¹' U,
    (A.chart j).isOpen_inter_preimage_symm U.isOpen⟩

def SmoothOn (U : Opens M) (α : Section (E := E) (B := B) p) : Prop :=
  ∀ j,ContDiffOn ℝ ∞ (coordinate A α j) (domain A U j)

theorem coordinate_congr_at (α β : Section (E := E) (B := B) p)
    (j : A.Index) (y : E) (h : α ((A.chart j).symm y)=β ((A.chart j).symm y)) :
    coordinate A α j y=coordinate A β j y := by
  unfold coordinate SmoothBundle.CoordinateCover.formCoordinate
  rw [h]

theorem coordinate_eventuallyEq (α β : Section (E := E) (B := B) p)
    (U : Opens M) (j : A.Index) {y : E} (hy : y ∈ domain A U j)
    (h : ∀ x ∈ U,α x=β x) :
    coordinate A α j =ᶠ[𝓝 y] coordinate A β j := by
  filter_upwards [(domain A U j).isOpen.mem_nhds hy] with z hz
  exact coordinate_congr_at A α β j z (h _ hz.2)

theorem smoothOn_congr {U : Opens M} {α β : Section (E := E) (B := B) p}
    (hα : SmoothOn A U α) (h : ∀ x ∈ U,β x=α x) : SmoothOn A U β := by
  intro j
  apply (hα j).congr
  intro y hy
  exact coordinate_congr_at A β α j y (h _ hy.2)

theorem smoothOn_mono {U V : Opens M} (h : U ≤ V)
    {α : Section (E := E) (B := B) p} (hα : SmoothOn A V α) : SmoothOn A U α :=
  fun j ↦ (hα j).mono (fun _ hy ↦ ⟨hy.1,h hy.2⟩)

def space (U : Opens M) (p : ℕ) : Submodule ℂ (Section (E := E) (B := B) p) where
  carrier := {α | SmoothOn A U α ∧ ∀ x,x ∉ U → α x=0}
  zero_mem' := ⟨by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j 0) _
    rw [map_zero]
    exact contDiffOn_const,fun _ _ ↦ rfl⟩
  add_mem' hα hβ := ⟨by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j (_+_)) _
    rw [map_add]
    exact (hα.1 j).add (hβ.1 j),fun x hx ↦ by simp [hα.2 x hx,hβ.2 x hx]⟩
  smul_mem' z α hα := ⟨by
    intro j
    change ContDiffOn ℝ ∞ (coordinateLM A j (z • α)) _
    rw [map_smul]
    exact (hα.1 j).const_smul z,fun x hx ↦ by simp [hα.2 x hx]⟩

abbrev Space (U : Opens M) (p : ℕ) := space A U p

theorem ext {U : Opens M} {α β : Space A U p} (h : ∀ x ∈ U,α.val x=β.val x) : α=β := by
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · exact h x hx
  · rw [α.property.2 x hx,β.property.2 x hx]

def pack (U : Opens M) (α : Section (E := E) (B := B) p) (hα : SmoothOn A U α) : Space A U p := by
  classical
  exact ⟨fun x ↦ if x ∈ U then α x else 0,
    smoothOn_congr A hα (fun x hx ↦ ite_eq_left hx),fun x hx ↦ ite_eq_right hx⟩

theorem pack_apply (U : Opens M) (α : Section (E := E) (B := B) p) (hα : SmoothOn A U α)
    {x : M} (hx : x ∈ U) : (pack A U α hα).val x=α x := by
  classical
  exact ite_eq_left hx

def restriction (U V : Opens M) (h : U ≤ V) : Space A V p →ₗ[ℂ] Space A U p where
  toFun α := pack A U α.val (smoothOn_mono A h α.property.1)
  map_add' α β := by
    apply ext A
    intro x hx
    simp only [pack_apply A U _ _ hx,Submodule.coe_add,Pi.add_apply]
  map_smul' z α := by
    apply ext A
    intro x hx
    simp only [pack_apply A U _ _ hx,Submodule.coe_smul,Pi.smul_apply,RingHom.id_apply]

theorem restriction_apply (U V : Opens M) (h : U ≤ V) (α : Space A V p)
    {x : M} (hx : x ∈ U) : (restriction A U V h α).val x=α.val x :=
  pack_apply A U α.val (smoothOn_mono A h α.property.1) hx

theorem restriction_refl (U : Opens M) (α : Space A U p) : restriction A U U le_rfl α=α :=
  ext A (fun _ hx ↦ restriction_apply A U U le_rfl α hx)

theorem restriction_comp (U V W : Opens M) (hUV : U ≤ V) (hVW : V ≤ W) (α : Space A W p) :
    restriction A U V hUV (restriction A V W hVW α)=restriction A U W (hUV.trans hVW) α := by
  apply ext A
  intro x hx
  rw [restriction_apply A U V hUV _ hx,restriction_apply A V W hVW α (hUV hx),
    restriction_apply A U W (hUV.trans hVW) α hx]

theorem smoothOn_top_iff (α : Section (E := E) (B := B) p) :
    SmoothOn A ⊤ α ↔ ∀ j,ContDiffOn ℝ ∞ (coordinate A α j) (A.chart j).target := by
  change (∀ j,ContDiffOn ℝ ∞ (coordinate A α j)
    ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (Set.univ : Set M))) ↔ _
  simp only [Set.preimage_univ,Set.inter_univ]

def globalEquiv (p : ℕ) : Space A ⊤ p ≃ₗ[ℂ] Forms A p where
  toFun α := ⟨α.val,(smoothOn_top_iff A α.val).mp α.property.1⟩
  invFun α := ⟨α.val,(smoothOn_top_iff A α.val).mpr α.property,fun _ h ↦ (h trivial).elim⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ANNS.BundleConnection.Primal.Open
