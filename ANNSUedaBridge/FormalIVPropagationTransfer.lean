module

public import ANNSUedaBridge.FormalIVRelativeConstancy

/-! # ANNS IV.2.14. Transfer between a space, an open chart and an ambient embedding -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {X : Type} [TopologicalSpace X] {x y : X}
variable {D G K B : Set X}

variable {Y : Type} [TopologicalSpace Y] {j : X → Y}

theorem Stable.pull {A C : Set Y} (c : Continuous j)
    (h : Stable A C (j x)) : Stable (j ⁻¹' A) (j ⁻¹' C) x :=
  (c.tendsto x).eventually h

theorem push_nhds (j₀ : IsEmbedding j) {P : Y → Prop} (h : ∀ᶠ y in 𝓝 x, j y ∈ j '' G → P (j y)) :
    ∀ᶠ z in 𝓝 (j x), z ∈ j '' G → P z := by
  rw [j₀.isInducing.nhds_eq_comap] at h
  obtain ⟨O,o,t⟩ := mem_comap.mp h
  filter_upwards [o] with z hz
  rintro ⟨y,hy,rfl⟩
  exact t (show y ∈ j ⁻¹' O from hz) (mem_image_of_mem _ hy)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem image_iff (e : Injective j) : j x ∈ j '' G ↔ x ∈ G := by
  constructor
  · rintro ⟨u,hu,q⟩
    exact e q ▸ hu
  · exact mem_image_of_mem j

theorem Stable.image (j₀ : IsEmbedding j) (h : Stable G B x) :
    Stable (j '' G) (j '' B) (j x) := by
  apply push_nhds j₀
  filter_upwards [h] with y hy
  simpa only [image_iff j₀.injective] using hy

theorem point_mem_image (j₀ : IsEmbedding j) :
    j x ∈ closure (j '' G ∩ j '' B) ↔ x ∈ closure (G ∩ B) := by
  rw [← image_inter j₀.injective,j₀.isInducing.closure_eq_preimage_closure_image]
  rfl

theorem Propagates.of_image (j₀ : IsEmbedding j)
    (p : Propagates (j '' K) (j '' G) (j x)) : Propagates K G x := by
  intro W w
  rw [j₀.isInducing.nhds_eq_comap] at w
  obtain ⟨D,d,u⟩ := mem_comap.mp w
  obtain ⟨O,o,t⟩ := p D d
  refine ⟨j ⁻¹' O,j₀.continuous.continuousAt o,?_⟩
  intro B h b y ky v e
  have a : ∀ z ∈ j '' K, z ∈ D → ∀ᶠ q in 𝓝 z, q ∈ j '' G → Stable (j '' G) (j '' B) q := by
    rintro _ ⟨r,kr,rfl⟩ dr
    apply push_nhds j₀
    filter_upwards [h r kr (u (show r ∈ j ⁻¹' D from dr))] with s hs
    intro g
    exact (hs ((image_iff j₀.injective).mp g)).image j₀
  exact t _ a (mt (point_mem_image j₀).mp b) (j y) (mem_image_of_mem _ ky) v
    ((point_mem_image j₀).mpr e)

theorem Propagates.of_open {A C : Set Y} (j₀ : IsOpenEmbedding j)
    (p : Propagates (j ⁻¹' A) (j ⁻¹' C) x) : Propagates A C (j x) := by
  intro W w
  obtain ⟨V,v,t⟩ := p (j ⁻¹' W) (j₀.continuous.continuousAt w)
  refine ⟨j '' V,j₀.isOpenMap.image_mem_nhds v,?_⟩
  intro B h b
  have d (z : X) : z ∈ closure (j ⁻¹' C ∩ j ⁻¹' B) ↔ j z ∈ closure (C ∩ B) := by
    rw [← preimage_inter,← j₀.isOpenMap.preimage_closure_eq_closure_preimage j₀.continuous]
    rfl
  have a : ∀ z ∈ j ⁻¹' A, z ∈ j ⁻¹' W →
      ∀ᶠ q in 𝓝 z, q ∈ j ⁻¹' C → Stable (j ⁻¹' C) (j ⁻¹' B) q := by
    intro r kr wr
    filter_upwards [(j₀.continuous.tendsto r).eventually (h _ kr wr)] with s hs
    exact fun g => (hs g).pull j₀.continuous
  rintro _ ky ⟨r,hr,rfl⟩
  exact mt (d r).mpr (t _ a (mt (d x).mp b) r ky hr)

end Along

end ANNS.ChapterIV.SteinLimit
