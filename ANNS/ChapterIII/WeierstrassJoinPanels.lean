module

public import ANNS.ChapterIII.WeierstrassCorrespondence
public import ANNS.ChapterIII.WeierstrassJoin
public import ANNS.ChapterIII.WeierstrassSplit

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {U : Triangulation Y κ} {f : Y → X} {B : Set ι}

/-- A compact parametrization of the graph over one new simplex. -/
def Realized (T : Triangulation X ι) (U : Triangulation Y κ) (f : Y → X)
    (B : Set ι) (s : Finset κ) (t : Finset ι) : Prop :=
  ∃ (D : Type) (_ : TopologicalSpace D) (_ : CompactSpace D)
    (c : D → κ ⊕ ι → ℝ) (g : D → X), Continuous c ∧ Continuous g ∧
      range c = closedFace (joinLabel s t) ∧ ∀ d, Matches T U f B (g d) (c d)

variable {s : Finset κ} {t r : Finset ι}

def atFace (T : Triangulation X ι) (ht : t ∈ T.complex.faces) (z : closedFace t) :=
  T.homeomorph.symm ⟨z.val,t,ht,z.property⟩

theorem atFace_val (ht : t ∈ T.complex.faces) (z : closedFace t) :
    (T.homeomorph (atFace T ht z)).val = z.val := by
  unfold atFace
  rw [Homeomorph.apply_symm_apply]

theorem continuous_atFace (ht : t ∈ T.complex.faces) : Continuous (atFace T ht) :=
  T.homeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)

theorem Replacement.lower_point (h : Replacement T U f B) (y : Y) :
    Matches T U f B (f y) (joinWeight 1 (U.homeomorph y).val 0) := by
  have hz := (h.full _).mp (mem_range_self y)
  refine ⟨fun i => ?_,Or.inr ⟨1,y,one_pos,?_,?_⟩⟩
  · by_cases hi : i ∈ B
    · simp [joinWeight,hi]
    simp [joinWeight,hi,hz i hi]
  · funext i
    by_cases hi : i ∈ B
    · simp [part,hi]
    simp [part,hi,hz i hi]
  funext i
  simp [joinWeight]

theorem Replacement.lower_panel (h : Replacement T U f B) (hs : s ∈ U.complex.faces) :
    Realized T U f B s ∅ := by
  let _ : CompactSpace ↥(closedFace s) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  refine ⟨↥(closedFace s),inferInstance,inferInstance,fun z => joinWeight 1 z.val 0,
    f ∘ atFace U hs,?_,h.cont.comp (continuous_atFace hs),?_,?_⟩
  · apply continuous_pi
    rintro (i|i)
    · exact continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)
    exact continuous_const
  · exact Subset.antisymm (range_subset_iff.mpr (fun z => join_left z.property))
      (fun _ hw => join_left_surj hw)
  intro z
  have hm := h.lower_point (atFace U hs z)
  rw [atFace_val] at hm
  exact hm

theorem upper_point {x : X} (hx : ∀ i ∈ B, (T.homeomorph x).val i = 0) :
    Matches T U f B x (joinWeight 0 0 (T.homeomorph x).val) := by
  refine ⟨fun i => ?_,Or.inl ⟨?_,?_⟩⟩
  · by_cases hi : i ∈ B
    · simp [joinWeight,hi,hx i hi]
    simp [joinWeight,hi]
  · funext i
    by_cases hi : i ∈ B
    · simp [part,hi,hx i hi]
    simp [part,hi]
  funext i
  simp [joinWeight]

theorem upper_panel (ht : t ∈ T.complex.faces) (ho : ∀ i ∈ t, i ∉ B) :
    Realized T U f B ∅ t := by
  let _ : CompactSpace ↥(closedFace t) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  refine ⟨↥(closedFace t),inferInstance,inferInstance,fun z => joinWeight 0 0 z.val,
    atFace T ht,?_,continuous_atFace ht,?_,?_⟩
  · apply continuous_pi
    rintro (i|i)
    · exact continuous_const
    exact continuous_const.mul ((continuous_apply i).comp continuous_subtypeVal)
  · exact Subset.antisymm (range_subset_iff.mpr (fun z => join_right z.property))
      (fun _ hw => join_right_surj hw)
  intro z
  have hx : ∀ i ∈ B, (T.homeomorph (atFace T ht z)).val i = 0 := by
    rw [atFace_val]
    exact fun i hi => z.property.2.1 i fun hit => ho i hit hi
  have hm := upper_point (U := U) (f := f) hx
  rw [atFace_val] at hm
  exact hm

theorem Replacement.mixed_point (h : Replacement T U f B) (y : Y) {v : ι → ℝ}
    (hv : ∀ i ∈ B, v i = 0) {a : ℝ} (ha : 0 ≤ a) {x : X}
    (hx : (T.homeomorph x).val = mix a (T.homeomorph (f y)).val v) :
    Matches T U f B x (joinWeight a (U.homeomorph y).val v) := by
  have hz := (h.full _).mp (mem_range_self y)
  have hp : part B (T.homeomorph x).val = a • (T.homeomorph (f y)).val := by
    funext i
    by_cases hi : i ∈ B
    · simp [part,hi,hx,mix,hv i hi]
    simp [part,hi,hz i hi]
  constructor
  · intro i
    by_cases hi : i ∈ B
    · simp [joinWeight,hi,hv i hi]
    simp [joinWeight,hi,hx,mix,hz i hi]
  rcases ha.eq_or_lt with rfl|ha'
  · exact Or.inl ⟨by rw [hp,zero_smul],by funext i; simp [joinWeight]⟩
  exact Or.inr ⟨a,y,ha',hp,rfl⟩

theorem Replacement.mixed_panel (h : Replacement T U f B)
    (hs : s ∈ U.complex.faces) (ht : t ∈ T.complex.faces)
    (ho : ∀ i ∈ t, i ∉ B) (hr : r ∈ T.complex.faces) (htr : t ⊆ r)
    (hsub : ∀ y ∈ CWBridge.patch U s, f y ∈ CWBridge.patch T r) :
    Realized T U f B s t := by
  let _ : CompactSpace ↥(closedFace s) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  let _ : CompactSpace ↥(closedFace t) := isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace _)
  let D := Icc (0 : ℝ) 1 × ↥(closedFace s) × ↥(closedFace t)
  let y : D → Y := fun d => atFace U hs d.2.1
  have cy : Continuous y := (continuous_atFace hs).comp (continuous_fst.comp continuous_snd)
  let u : D → ι → ℝ := fun d => (T.homeomorph (f (y d))).val
  have cu : Continuous u := continuous_subtypeVal.comp (T.homeomorph.continuous.comp (h.cont.comp cy))
  have hu (d : D) : u d ∈ closedFace r := by
    apply hsub
    change (U.homeomorph (atFace U hs _)).val ∈ closedFace s
    rw [atFace_val]
    exact d.2.1.property
  let z : D → closedFace r := fun d =>
    ⟨_,mix_mem d.1.property (hu d) (closedFace_mono htr d.2.2.property)⟩
  have ca : Continuous (fun d : D => d.1.val) := continuous_subtypeVal.comp continuous_fst
  have cv : Continuous (fun d : D => d.2.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  have cz : Continuous z := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact (ca.mul ((continuous_apply i).comp cu)).add
      ((continuous_const.sub ca).mul ((continuous_apply i).comp cv))
  refine ⟨D,inferInstance,inferInstance,fun d => joinWeight d.1.val d.2.1.val d.2.2.val,
    atFace T hr ∘ z,?_,(continuous_atFace hr).comp cz,?_,?_⟩
  · apply continuous_pi
    rintro (i|i)
    · exact ca.mul ((continuous_apply i).comp
        (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))
    exact (continuous_const.sub ca).mul ((continuous_apply i).comp cv)
  · apply Subset.antisymm (range_subset_iff.mpr
      (fun d => join_mem d.1.property d.2.1.property d.2.2.property))
    intro w hw
    obtain ⟨a,b,c,e⟩ := join_surj (U.complex.isRelLowerSet_faces hs).1
      (T.complex.isRelLowerSet_faces ht).1 hw
    exact ⟨⟨a,b,c⟩,e⟩
  intro d
  have hm := h.mixed_point (y d)
    (v := d.2.2.val) (fun i hi => d.2.2.property.2.1 i (fun hit => ho i hit hi))
    d.1.property.1 (atFace_val hr (z d))
  change Matches _ _ _ _ _ (joinWeight _ (U.homeomorph (atFace U hs d.2.1)).val _) at hm
  rw [atFace_val] at hm
  exact hm

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
