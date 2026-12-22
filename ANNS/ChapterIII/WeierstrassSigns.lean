module

public import ANNS.ChapterIII.WeierstrassCompact

/-! # Local triangulation of arbitrary finite analytic sign conditions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Filter Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Triangulations Underlying CWBridge ComplexTangent WeierstrassLift

variable {X I ι : Type} [TopologicalSpace X] {C : X → Chart X} {S : I → Set X}

theorem sign_on_faces {T : Triangulation X ι} {f : X → ℝ} (hc : Continuous f)
    (h : OnFaces T {x | f x = 0}) {x y : X} (e : Shared T x y) :
    (f x < 0 ↔ f y < 0) ∧ (f x ≤ 0 ↔ f y ≤ 0) := by
  have strict : ∀ {p q}, Shared T p q → f p < 0 → f q < 0 := by
    rintro p q ⟨s,hp,hq⟩ hn
    by_contra! he
    let D := stratum T s
    let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
      (FiniteLift.stratum_preconnected (hp.mem (T.homeomorph p).property))
    have c : Continuous (fun z : D => f z.val) := hc.comp continuous_subtypeVal
    obtain ⟨z,hz⟩ := intermediate_value_univ₂ (a := (⟨p,hp⟩ : D)) (b := (⟨q,hq⟩ : D))
      c (continuous_const (y := (0 : ℝ))) hn.le he
    exact hn.ne (h.shared (show Shared T z.val p from ⟨s,z.property,hp⟩) hz)
  have he : f x = 0 ↔ f y = 0 := ⟨h.shared e,h.shared e.symm⟩
  have hn : f x < 0 ↔ f y < 0 := ⟨strict e,strict e.symm⟩
  exact ⟨hn,by rw [le_iff_lt_or_eq,le_iff_lt_or_eq,hn,he]⟩

theorem local_signs [Finite I] {n : ℕ} (ha : RealAtlas C n)
    (x : X) (F : I → H (C x).dim → ℝ) (hF : ∀ i, AnalyticAt ℝ (F i) ((C x).e x))
    {O : Set X} (ho : O ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      ∃ κ : Type, ∃ T : Triangulation V κ, ∀ {y z : V}, Shared T y z → ∀ i,
        (F i ((C x).e y.val) < 0 ↔ F i ((C x).e z.val) < 0) ∧
        (F i ((C x).e y.val) ≤ 0 ↔ F i ((C x).e z.val) ≤ 0) := by
  let e := (C x).e
  have hx : x ∈ e.source := ha.2.1 x
  let c := Homeomorph.addRight (e x)
  have hc : c 0 = e x := zero_add _
  have hc' : AnalyticAt ℝ c 0 := analyticAt_id.add analyticAt_const
  let g i := F i ∘ c
  have hg (i : I) : AnalyticAt ℝ (g i) 0 := (hF i).comp_of_eq hc' hc
  have hE : ∀ᶠ u in 𝓝 (0 : H (C x).dim), ∀ i, ContinuousAt (g i) u :=
    eventually_all.mpr fun i => (hg i).eventually_analyticAt.mono fun _ h => h.continuousAt
  have hv : Tendsto (e.symm ∘ c) (𝓝 0) (𝓝 x) := by
    have hh : Tendsto c (𝓝 0) (𝓝 (e x)) := hc ▸ c.continuous.tendsto 0
    have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) :=
      by simpa only [e.left_inv hx] using (e.symm.continuousAt (e.map_source hx)).tendsto
    exact ht.comp hh
  have ht : c ⁻¹' e.target ∈ 𝓝 0 :=
    (e.open_target.preimage c.continuous).mem_nhds (show c 0 ∈ e.target by rw [hc]; exact e.map_source hx)
  obtain ⟨D,hD,hz,hu,κ,T,hT⟩ := WeierstrassLift.finite_dimensional (H (C x).dim) I g hg _
    (inter_mem ht (inter_mem (hv ho) hE))
  let j (y : D) := e.symm (c y.val)
  have hsub : c '' D ⊆ e.target := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hu hy).1
  have hj : IsEmbedding j := by
    let k : D → e.target := fun y => ⟨c y.val,(hu y.property).1⟩
    have hk : IsEmbedding k := IsEmbedding.of_comp
      ((c.continuous.comp continuous_subtypeVal).subtype_mk _)
      continuous_subtypeVal (c.isEmbedding.comp IsEmbedding.subtypeVal)
    exact e.symm.isOpenEmbedding_restrict.isEmbedding.comp hk
  have hr : range j = e.symm '' (c '' D) := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,⟨_,u.property,rfl⟩,rfl⟩
    rintro ⟨_,⟨u,hu',rfl⟩,rfl⟩
    exact ⟨⟨u,hu'⟩,rfl⟩
  let d := hj.toHomeomorph.symm
  have hopen : IsOpen (range j) := by
    rw [hr]
    exact e.symm.isOpen_image_of_subset_source (c.isOpenMap _ hD) hsub
  refine ⟨range j,hopen,⟨⟨0,hz⟩,?_⟩,?_,κ,along d T,?_⟩
  · change e.symm (c 0) = x
    rw [hc,e.left_inv hx]
  · rintro _ ⟨u,rfl⟩
    exact (hu u.property).2.1
  have eq (v : range j) : e v.val = c (d v).val := by
    have ev : j (d v) = v.val := congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply v)
    exact (congrArg e ev).symm.trans (e.right_inv (hu (d v).property).1)
  intro y z hyz i
  have he : Shared T (d y) (d z) := hyz
  have hg' : Continuous (fun u : D => g i u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((hu u.property).2.2 i).comp continuous_subtypeVal.continuousAt
  change (F i (e y.val) < 0 ↔ F i (e z.val) < 0) ∧ (F i (e y.val) ≤ 0 ↔ F i (e z.val) ≤ 0)
  rw [eq y,eq z]
  exact sign_on_faces hg' (hT i) he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
