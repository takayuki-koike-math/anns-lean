module

public import ANNS.ChapterI.EmbeddedBoundaryCurrents

/-! # Using ordinary submanifold slice charts and proper inclusions

In a smooth ambient chart the submanifold is a half-space in an affine
plane. The parameter inclusion and its projection need only be smooth and
left inverse. Points off the submanifold are handled automatically.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.EmbeddedBoundary
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

/-- A straightening chart with a smooth half-space slice. -/
structure Slice (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (Y : Set M) (n : ℕ) where
  chart : OpenPartialHomeomorph M E
  smooth : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  incl : Model n → E
  proj : E → Model n
  incl_smooth : ContDiff ℝ ∞ incl
  proj_smooth : ContDiff ℝ ∞ proj
  left : LeftInverse proj incl
  slice : ∀ z ∈ chart.source,z ∈ Y ↔ chart z ∈ incl '' halfSpace 0
  sign : ℝ
  unit_sign : |sign|=1

namespace Slice
variable [IsManifold 𝓘(ℝ,E) ∞ M] (S : Slice E Y n)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem inverse {x : M} (hx : x ∈ Y ∩ S.chart.source) :
    S.proj (S.chart x) ∈ halfSpace 0 ∧ S.incl (S.proj (S.chart x))=S.chart x := by
  obtain ⟨y,hy,he⟩ := (S.slice _ hx.2).mp hx.1
  rw [← he,S.left]
  exact ⟨hy,rfl⟩

def patch : Patch E Y n where
  ambient := S.chart.source
  domain := S.incl ⁻¹' S.chart.target
  open_ambient := S.chart.open_source
  open_domain := S.chart.open_target.preimage S.incl_smooth.continuous
  param := S.chart.symm ∘ S.incl
  coord := S.proj ∘ S.chart
  smooth := (contMDiffOn_symm_of_mem_maximalAtlas S.smooth).comp
    S.incl_smooth.contMDiff.contMDiffOn (fun _ h ↦ h)
  inverse_smooth := S.proj_smooth.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas S.smooth)
  maps := by
    intro x hx
    have h := S.chart.map_target hx.1
    exact ⟨(S.slice _ h).mpr ⟨x,hx.2,(S.chart.right_inv hx.1).symm⟩,h⟩
  inverse_maps := by
    intro x hx
    exact ⟨show S.incl (S.proj (S.chart x)) ∈ S.chart.target by
      rw [(S.inverse hx).2]; exact S.chart.map_source hx.2,(S.inverse hx).1⟩
  param_coord := by
    intro x hx
    simp only [Function.comp_apply,(S.inverse hx).2,S.chart.left_inv hx.2]
  coord_param := by
    intro x hx
    simp only [Function.comp_apply,S.chart.right_inv hx.1,S.left x]
  sign := S.sign
  unit_sign := S.unit_sign

end Slice

theorem closed_of_proper (h : IsProperMap (Subtype.val : Y → M)) : IsClosed Y := by
  simpa using h.isClosedMap _ isClosed_univ

def exterior (h : IsClosed Y) (x : M) : Patch E Y n where
  ambient := Yᶜ
  domain := ∅
  open_ambient := h.isOpen_compl
  open_domain := isOpen_empty
  param := fun _ ↦ x
  coord := fun _ ↦ 0
  smooth := contMDiffOn_const
  inverse_smooth := contMDiffOn_const
  maps := fun _ hz ↦ False.elim hz.1
  inverse_maps := fun _ hz ↦ False.elim (hz.2 hz.1)
  param_coord := fun _ hz ↦ False.elim (hz.2 hz.1)
  coord_param := fun _ hz ↦ False.elim hz.1
  sign := 1
  unit_sign := abs_one

def ofPatches {ι : Type*} (hp : IsProperMap (Subtype.val : Y → M)) (c : ι → Patch E Y n)
    (hc : ∀ x ∈ Y,∃ i,x ∈ (c i).ambient) (ho : ∀ i j,(c i).Agrees (c j)) :
    Atlas E Y n (ι ⊕ M) where
  closed := closed_of_proper hp
  patch := Sum.elim c (exterior (closed_of_proper hp))
  covers := by
    intro x
    by_cases h : x ∈ Y
    · obtain ⟨i,hi⟩ := hc x h
      exact ⟨.inl i,hi⟩
    · exact ⟨.inr x,h⟩
  oriented := by
    rintro (i|x) (j|y)
    · exact ho i j
    · exact fun _ h ↦ False.elim (h.2 ((c i).maps h.1).1)
    · exact fun _ h ↦ False.elim h.1.1
    · exact fun _ h ↦ False.elim h.1.1

def ofSlices [IsManifold 𝓘(ℝ,E) ∞ M] {ι : Type*}
    (hp : IsProperMap (Subtype.val : Y → M)) (c : ι → Slice E Y n)
    (hc : ∀ x ∈ Y,∃ i,x ∈ (c i).chart.source)
    (ho : ∀ i j,(c i).patch.Agrees (c j).patch) : Atlas E Y n (ι ⊕ M) :=
  ofPatches hp (fun i ↦ (c i).patch) hc ho

end ANNS.EmbeddedBoundary
