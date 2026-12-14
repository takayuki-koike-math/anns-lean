module

public import ANNS.ChapterI.GreeneCriterion
public import Mathlib.Topology.ShrinkingLemma
public import ANNS.ChapterI.TriangulatedGoodCover

/-! # I.8.66 — from triangulations to the compact cover of Greene–Wu, Lemma 10
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace Metric
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
variable {M : Type*} [TopologicalSpace M] {U V K : Set M}

/-- Removing a closed set with a connected open collar preserves connectedness.
The collar need only be connected outside the removed set. -/
theorem collar_sdiff (hu : IsPreconnected U) (hk : IsClosed K) (hv : IsOpen V)
    (hkv : K ⊆ V) (hvu : V ⊆ U) (hc : IsPreconnected (V \ K)) :
    IsPreconnected (U \ K) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B ha hb hs hd
  have aux (P Q : Set M) (hp : IsOpen P) (hq : IsOpen Q)
      (hpq : U \ K ⊆ P ∪ Q) (hdj : (U \ K) ∩ (P ∩ Q) = ∅)
      (hvp : V \ K ⊆ P) : U \ K ⊆ P ∨ U \ K ⊆ Q := by
    have he : U ⊆ (V ∪ (P \ K)) ∪ (Q \ K) := by
      intro x hx
      by_cases h : x ∈ K
      · exact Or.inl (Or.inl (hkv h))
      rcases hpq ⟨hx,h⟩ with h'|h'
      · exact Or.inl (Or.inr ⟨h',h⟩)
      · exact Or.inr ⟨h',h⟩
    have hd' : U ∩ ((V ∪ (P \ K)) ∩ (Q \ K)) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨hx,hx',hxq,hxn⟩
      have hxP : x ∈ P := hx'.elim (fun h ↦ hvp ⟨h,hxn⟩) (fun h ↦ h.1)
      exact notMem_empty x (hdj ▸ (show x ∈ (U \ K) ∩ (P ∩ Q) from ⟨⟨hx,hxn⟩,hxP,hxq⟩))
    rcases isPreconnected_iff_subset_of_disjoint.mp hu _ _ (hv.union (hp.sdiff hk))
      (hq.sdiff hk) he hd' with h|h
    · exact Or.inl fun _ hx ↦ (h hx.1).elim (fun hv' ↦ hvp ⟨hv',hx.2⟩) (fun h' ↦ h'.1)
    · exact Or.inr fun _ hx ↦ (h hx.1).1
  have hvs : V \ K ⊆ U \ K := sdiff_subset_sdiff_left hvu
  have hdv : (V \ K) ∩ (A ∩ B) = ∅ :=
    subset_empty_iff.mp ((inter_subset_inter_left _ hvs).trans hd.subset)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc A B ha hb (hvs.trans hs) hdv with h|h
  · exact aux A B ha hb hs hd h
  · exact (aux B A hb ha (by rwa [union_comm]) (by rwa [inter_comm B]) h).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem bigger_ball {z : E} {V : Set E} (hv : IsOpen V) {r : ℝ} (hs : closedBall z r ⊆ V) :
    ∃ R : ℝ,r < R ∧ ball z R ⊆ V := by
  let D := closedBall z (r+1) \ V
  by_cases h : D.Nonempty
  · obtain ⟨x,hx,hm⟩ := (show IsCompact D from (isCompact_closedBall z (r+1)).of_isClosed_subset
      (isClosed_closedBall.sdiff hv) sdiff_subset).exists_isMinOn h
      (continuous_id.dist (continuous_const (y := z))).continuousOn
    have hx' : r < dist x z := lt_of_not_ge (fun he ↦ hx.2 (hs (by exact mem_closedBall.mpr he)))
    refine ⟨min (dist x z) (r+1),lt_min hx' (by linarith),?_⟩
    intro y hy
    have hy' : dist y z < min (dist x z) (r+1) := mem_ball.mp hy
    by_contra hyv
    exact (lt_min_iff.mp hy').1.not_ge (hm ⟨mem_closedBall.mpr (lt_min_iff.mp hy').2.le,hyv⟩)
  · exact ⟨r+1,by linarith,fun y hy ↦ by_contra fun hy' ↦ h ⟨y,ball_subset_closedBall hy,hy'⟩⟩

variable [T2Space M]

/-- A closed coordinate ball does not separate any connected open neighbourhood. -/
theorem nonseparating_disc (he : 1 < Module.rank ℝ E) (e : OpenPartialHomeomorph E M)
    {z : E} {r : ℝ} (hr : 0 ≤ r) (hd : closedBall z r ⊆ e.source)
    (ho : IsOpen U) (hu : IsPreconnected U) (hs : e '' closedBall z r ⊆ U) :
    IsPreconnected (U \ (e '' closedBall z r)) := by
  have hc := (isCompact_closedBall z r).image_of_continuousOn (e.continuousOn.mono hd)
  obtain ⟨R,hR,hb⟩ := bigger_ball (e.isOpen_inter_preimage ho)
    (show closedBall z r ⊆ e.source ∩ e ⁻¹' U from
      subset_inter hd (image_subset_iff.mp hs))
  have ht := hb.trans inter_subset_left
  have h₁ := closedBall_subset_ball hR (x := z)
  refine collar_sdiff hu hc.isClosed (e.isOpen_image_of_subset_source isOpen_ball ht)
    (image_mono h₁) (image_subset_iff.mpr (hb.trans inter_subset_right)) ?_
  have hi := (e.injOn.mono ht).image_sdiff (t := closedBall z r)
  rw [inter_eq_self_of_subset_right h₁] at hi
  rw [← hi]
  exact (shell he z hr).image e (e.continuousOn.mono (sdiff_subset.trans ht))

/-- Enlarge a compact core to a nonseparating compactum inside the same cell. -/
theorem compact_core (he : 1 < Module.rank ℝ E) (e : OpenPartialHomeomorph E M)
    (hfull : e.source = univ) (hk : IsCompact K) (hs : K ⊆ e.target) :
    ∃ D : Set M, K ⊆ interior D ∧ D ⊆ e.target ∧ IsCompact D ∧ IsConnected D ∧
      ∀ W : Set M,IsOpen W → IsConnected W → D ⊆ W → IsPreconnected (W \ D) := by
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn (e.continuousOn_symm.mono hs)
  let r := max b 0 + 1
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : closedBall (0 : E) r ⊆ e.source := by simp [hfull]
  have hc := e.continuousOn.mono hd
  refine ⟨e '' closedBall 0 r,?_,image_subset_iff.mpr (fun _ hx ↦ e.map_source (hd hx)),
    (isCompact_closedBall 0 r).image_of_continuousOn hc,(isConnected_closedBall hr).image e hc,
    fun _ ho hu ↦ nonseparating_disc he e hr hd ho hu.2⟩
  intro x hx
  have hx' : e.symm x ∈ ball 0 r := by
    rw [mem_ball,dist_zero_right]
    exact (hb x hx).trans_lt ((le_max_left b 0).trans_lt (lt_add_one _))
  apply interior_maximal (image_mono ball_subset_closedBall)
    (e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hd))
  exact ⟨e.symm x,hx',e.right_inv (hs hx)⟩


variable {k : ℕ}

/-- Topological open cells, e.g. open stars of vertices in a locally finite
combinatorial triangulation, grouped by the dimensions of the original faces. -/
structure ColouredCells (M E : Type*) [TopologicalSpace M] [TopologicalSpace E] (k : ℕ) where
  cell : Fin k × ℕ → OpenPartialHomeomorph E M
  full : ∀ i,(cell i).source = univ
  small : ∀ i,IsCompact (closure (cell i).target)
  separate : ∀ j a b,a ≠ b → Disjoint (cell (j,a)).target (cell (j,b)).target
  localFinite : LocallyFinite (fun i ↦ (cell i).target)
  cover : ⋃ i,(cell i).target = univ

/-- Shrink the cover using normality, then enlarge each compact core to a closed
coordinate disc. The interiors still cover, without adding any new colours. -/
theorem ColouredCells.shrink [NormalSpace M] (F : ColouredCells M E k)
    (he : 1 < Module.rank ℝ E) :
    ∃ C : Fin k → Colour M,(∀ j i,(C j).part i ⊆ (F.cell (j,i)).target) ∧
      ∀ x,∃ j i,x ∈ interior ((C j).part i) := by
  obtain ⟨v,hv,ho,hs⟩ := exists_iUnion_eq_closed_subset (fun i ↦ (F.cell i).open_target)
    F.localFinite.point_finite F.cover
  have hc (i) := (F.small i).of_isClosed_subset (ho i) ((hs i).trans subset_closure)
  choose D hD hd hK hC hN using fun i ↦ compact_core he (F.cell i) (F.full i) (hc i) (hs i)
  let C : Fin k → Colour M := fun j ↦ {
    part := fun i ↦ D (j,i)
    compact := fun i ↦ hK (j,i)
    connected := fun i ↦ hC (j,i)
    separate := fun a b h ↦ (F.separate j a b h).mono (hd (j,a)) (hd (j,b))
    finite := by
      intro K h
      have hf := (F.localFinite.finite_nonempty_inter_compact h).preimage
        (show Injective (fun i : ℕ ↦ (j,i)) from fun _ _ heq ↦ (Prod.mk.inj heq).2).injOn
      exact hf.subset (fun i hi ↦ hi.mono (inter_subset_inter (hd (j,i)) Subset.rfl))
    nonseparating := fun i ↦ hN (j,i)
  }
  refine ⟨C,fun j i ↦ hd (j,i),fun x ↦ ?_⟩
  obtain ⟨⟨j,i⟩,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i,v i by rw [hv]; trivial)
  exact ⟨j,i,hD (j,i) hi⟩

open SimplicialStars
open scoped Classical

namespace Stars
variable {ι : Type*} {L : PreAbstractSimplicialComplex ι}

theorem le_one {s : Finset ι} {x : ι → ℝ} (hx : x ∈ closedFace s) (i : ι) :
    x i ≤ 1 := by
  by_cases hi : i ∈ s
  · exact (Finset.single_le_sum (f := x) (fun j _ ↦ hx.1 j) hi).trans_eq hx.2.2
  · rw [hx.2.1 _ hi]; exact zero_le_one

theorem compact_face (s : L.faces) : IsCompact (closedFaceIn L s) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' closedFaceIn L s = closedFace s.val := by
    ext x
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy,
      fun hx ↦ ⟨⟨x,s.val,s.property,hx⟩,hx,rfl⟩⟩
  rw [he]
  have h : closedFace s.val = {x : ι → ℝ | ∀ j,x j ∈ Icc (0:ℝ) 1} ∩
      (⋂ i ∈ (s.val : Set ι)ᶜ,{x | x i = 0}) ∩ {x | ∑ i ∈ s.val,x i = 1} := by
    ext x
    simp only [mem_inter_iff,mem_ofPred_eq,mem_iInter,mem_compl_iff,Finset.mem_coe]
    exact ⟨fun hx ↦ ⟨⟨fun j ↦ ⟨hx.1 j,le_one hx j⟩,hx.2.1⟩,hx.2.2⟩,
      fun hx ↦ ⟨fun i ↦ (hx.1.1 i).1,hx.1.2,hx.2⟩⟩
  rw [h]
  exact ((isCompact_pi_infinite (fun _ ↦ isCompact_Icc)).inter_right
    (isClosed_iInter (fun i ↦ isClosed_iInter fun _ ↦ isClosed_eq (continuous_apply i)
      continuous_const))).inter_right (isClosed_eq (by fun_prop) continuous_const)

def apex (v : Vertex L) : realization L :=
  ⟨barycenter {v.val},{v.val},v.property,barycenter_mem _ (Finset.singleton_nonempty _)⟩

@[simp] theorem apex_one (v : Vertex L) : (apex v).val v.val = 1 := by
  simp [apex,barycenter]

theorem apex_unique (v : Vertex L) (x : realization L) (hx : x.val v.val = 1) :
    x = apex v := by
  obtain ⟨s,_,hs⟩ := x.property
  have hv : v.val ∈ s := by
    by_contra hn
    simp [hs.2.1 _ hn] at hx
  have hz : ∑ j ∈ s.erase v.val,x.val j = 0 := by
    rw [Finset.sum_erase_eq_sub hv,hs.2.2,hx,sub_self]
  apply Subtype.ext
  funext i
  by_cases h : i = v.val
  · rwa [h,apex_one]
  have hi : x.val i = 0 := by
    by_cases hi : i ∈ s
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ hs.1 j)).mp hz i
        (Finset.mem_erase.mpr ⟨h,hi⟩)
    · exact hs.2.1 _ hi
  simp [apex,barycenter,h,hi]

def cap (v : Vertex L) (a : ℝ) := {x : realization L | a ≤ x.val v.val}

theorem compact_cap (hl : LocallyFinite (closedFaceIn L)) (v : Vertex L)
    {a : ℝ} (ha : 0 < a) : IsCompact (cap v a) := by
  have hf := hl.point_finite (apex v)
  refine (hf.isCompact_biUnion (fun s _ ↦ compact_face s)).of_isClosed_subset
    (isClosed_le continuous_const ((continuous_apply _).comp continuous_subtypeVal)) ?_
  intro x hx
  obtain ⟨s,hs,hxs⟩ := x.property
  have hv : v.val ∈ s := by
    by_contra hn
    exact (ha.trans_le hx).ne' (hxs.2.1 _ hn)
  exact mem_iUnion₂.mpr ⟨⟨s,hs⟩,closedFace_mono (Finset.singleton_subset_iff.mpr hv)
    (barycenter_mem _ (Finset.singleton_nonempty _)),hxs⟩


theorem connected_cap (v : Vertex L) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    IsConnected (cap v a) := by
  have h : apex v ∈ cap v a := by simpa [cap]
  refine ⟨⟨_,h⟩,IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  have H : StarConvex ℝ (apex v).val (Subtype.val '' cap v a) := by
    rintro _ ⟨x,hx,rfl⟩ b c hb hc he
    obtain ⟨s,hs,hxs⟩ := x.property
    have hv : v.val ∈ s := by
      by_contra hn
      exact (ha.trans_le hx).ne' (hxs.2.1 _ hn)
    have hm : (apex v).val ∈ closedFace s :=
      closedFace_mono (Finset.singleton_subset_iff.mpr hv)
        (barycenter_mem _ (Finset.singleton_nonempty _))
    refine ⟨⟨_,s,hs,convex_closedFace s hm hxs hb hc he⟩,?_,rfl⟩
    change a ≤ b * (apex v).val v.val + c * x.val v.val
    rw [apex_one]
    change a ≤ x.val v.val at hx
    nlinarith [mul_le_mul_of_nonneg_left ha' hb,mul_le_mul_of_nonneg_left hx hc]
  exact (H.isPathConnected (mem_image_of_mem _ h)).isConnected.2

def move (v : Vertex L) (p : realization L × ℝ) : ι → ℝ :=
  p.2 • (apex v).val + ((1-p.2)/(1-p.1.val v.val)) •
    (p.1.val - p.1.val v.val • (apex v).val)

theorem move_face (v : Vertex L) (x : realization L) (hx : 0 < x.val v.val)
    (hn : x ≠ apex v) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    move v (x,t) ∈ realization L ∧ move v (x,t) v.val = t := by
  obtain ⟨s,hs,hxs⟩ := x.property
  have hv : v.val ∈ s := by
    by_contra h
    exact hx.ne' (hxs.2.1 _ h)
  have hlt : x.val v.val < 1 :=
    lt_of_le_of_ne (le_one hxs _) (fun h ↦ hn (apex_unique _ _ h))
  have hm : (apex v).val ∈ closedFace s :=
    closedFace_mono (Finset.singleton_subset_iff.mpr hv)
      (barycenter_mem _ (Finset.singleton_nonempty _))
  have hi : move v (x,t) v.val = t := by simp [move]
  refine ⟨⟨s,hs,fun i ↦ ?_,fun i h ↦ ?_,?_⟩,hi⟩
  · by_cases h : i = v.val
    · rwa [h,hi]
    have hi' : (apex v).val i = 0 := by simp [apex,barycenter,h]
    simp only [move,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hi',
      mul_zero,zero_add,sub_zero]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hlt.le)) (hxs.1 i)
  · simp [move,hxs.2.1 _ h,hm.2.1 _ h]
  · simp only [move,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,hxs.2.2,hm.2.2,mul_one]
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    ring

theorem band (v : Vertex L) (hc : IsPreconnected (vertexStar L v \ {apex v}))
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1) :
    IsPreconnected ({x : realization L | a < x.val v.val} \ cap v b) := by
  let D := (vertexStar L v \ {apex v}) ×ˢ Ioo a b
  have hn : ∀ p ∈ D,(1:ℝ) - p.1.val v.val ≠ 0 :=
    fun p hp he ↦ hp.1.2 (apex_unique _ _ (sub_eq_zero.mp he).symm)
  have hm : ContinuousOn (move v) D := by
    unfold move
    refine ContinuousOn.add (Continuous.smul continuous_snd continuous_const).continuousOn
      (ContinuousOn.smul (ContinuousOn.div ?_ ?_ hn) ?_)
    · exact (continuous_const.sub continuous_snd).continuousOn
    · exact (continuous_const.sub ((continuous_apply v.val).comp
        (continuous_subtypeVal.comp continuous_fst))).continuousOn
    · exact ((continuous_subtypeVal.comp continuous_fst).sub
        (((continuous_apply v.val).comp (continuous_subtypeVal.comp continuous_fst)).smul
          continuous_const)).continuousOn
  have hi : move v '' D = Subtype.val '' ({x : realization L | a < x.val v.val} \ cap v b) := by
    ext y
    constructor
    · rintro ⟨⟨x,t⟩,⟨⟨hx,hx'⟩,ht,ht'⟩,rfl⟩
      obtain ⟨hy,he⟩ := move_face v x (by simpa [vertexStar,SimplicialStars.star] using hx)
        hx' (ha.trans ht).le (ht'.le.trans hb)
      refine ⟨⟨_,hy⟩,⟨?_,?_⟩,rfl⟩
      · exact ht.trans_eq he.symm
      · exact (he.trans_lt ht').not_ge
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      have hl : x.val v.val < b := lt_of_not_ge hx'
      have hl' := hl.trans_le hb
      refine ⟨(x,x.val v.val),⟨⟨?_,?_⟩,hx,hl⟩,?_⟩
      · simpa [vertexStar,SimplicialStars.star] using ha.trans hx
      · rintro (h : x = apex v)
        rw [h,apex_one] at hl'
        exact lt_irrefl _ hl'
      · simp [move,div_self (sub_pos.mpr hl').ne',add_sub_cancel]
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [← hi]
  exact (hc.prod isPreconnected_Ioo).image _ hm


theorem punctured (T : Triangulation M ι) [ChartedSpace E M] (he : 1 < Module.rank ℝ E)
    (v : T.Vertex) : IsPreconnected (vertexStar T.complex v \ {apex v}) := by
  have h : IsPreconnected (vertexStar T.complex v) := by
    have := vertexStar_contractible T.complex v
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  let p := T.homeomorph.symm (apex v)
  let e := chartAt E p
  have hp : p ∈ T.openStar v := by
    simp [p,Triangulation.openStar,vertexStar,SimplicialStars.star]
  have hi : closedBall (e p) 0 ⊆ e.symm.source := by
    rw [closedBall_zero,singleton_subset_iff]
    exact e.map_source (mem_chart_source E p)
  have hx : e.symm '' closedBall (e p) 0 = {p} := by
    rw [closedBall_zero,image_singleton,e.left_inv (mem_chart_source E p)]
  rw [← T.homeomorph.isPreconnected_preimage,preimage_sdiff]
  rw [show T.homeomorph ⁻¹' {apex v} = {p} by ext; simp [p,Homeomorph.eq_symm_apply]]
  rw [← hx]
  exact nonseparating_disc he e.symm le_rfl hi (T.isOpen_openStar v)
    (T.homeomorph.isPreconnected_preimage.mpr h) (by rw [hx]; exact singleton_subset_iff.mpr hp)

theorem nonseparating (hl : LocallyFinite (closedFaceIn L)) (v : Vertex L)
    (hc : IsPreconnected (vertexStar L v \ {apex v}))
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (W : Set (realization L))
    (ho : IsOpen W) (hu : IsConnected W) (hs : cap v b ⊆ W) :
    IsPreconnected (W \ cap v b) := by
  have hh : Continuous (fun x : realization L ↦ x.val v.val) :=
    (continuous_apply _).comp continuous_subtypeVal
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have h : ∃ c : ℝ,0 < c ∧ c < b ∧ {x : realization L | c < x.val v.val} ⊆ W := by
    by_cases hn : (cap v a \ W).Nonempty
    · have hk : IsCompact (cap v a \ W) := (compact_cap hl v ha).of_isClosed_subset
        ((compact_cap hl v ha).isClosed.sdiff ho) sdiff_subset
      obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hn hh.continuousOn
      refine ⟨x.val v.val,ha.trans_le hx.1,lt_of_not_ge (fun h ↦ hx.2 (hs h)),?_⟩
      intro y hy
      by_contra h
      exact (show x.val v.val < y.val v.val from hy).not_ge
        (hm ⟨(show a ≤ y.val v.val from (show a ≤ x.val v.val from hx.1).trans
          (show x.val v.val < y.val v.val from hy).le),h⟩)
    · exact ⟨a,ha,ha',fun y hy ↦ by_contra fun h ↦ hn ⟨y,(show a < y.val v.val from hy).le,h⟩⟩
  obtain ⟨c,hc',hc'',ht⟩ := h
  exact collar_sdiff hu.2 (compact_cap hl v hb).isClosed (isOpen_lt continuous_const hh)
    (fun _ hx ↦ hc''.trans_le hx) ht (band v hc hc' hb')


/-- Closed star, formed by all the closed simplices containing a given vertex. -/
def block (v : Vertex L) : Set (realization L) :=
  ⋃ s ∈ {s | apex v ∈ closedFaceIn L s},closedFaceIn L s

theorem compact_block (hl : LocallyFinite (closedFaceIn L)) (v : Vertex L) :
    IsCompact (block v) :=
  (hl.point_finite (apex v)).isCompact_biUnion (fun s _ ↦ compact_face s)

theorem subset_block (v : Vertex L) : vertexStar L v ⊆ block v := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := x.property
  have hv : v.val ∈ s := by
    by_contra hn
    exact (hx _ (Finset.mem_singleton_self _)).ne' (hxs.2.1 _ hn)
  exact mem_iUnion₂.mpr ⟨⟨s,hs⟩,closedFace_mono (Finset.singleton_subset_iff.mpr hv)
    (barycenter_mem _ (Finset.singleton_nonempty _)),hxs⟩

/-- A proper colouring of a pure complex. Every face extends to a face
using any prescribed colour, as happens for a barycentric subdivision. -/
structure Balanced (L : PreAbstractSimplicialComplex ι) (k : ℕ) where
  colour : Vertex L → Fin k
  proper : ∀ s ∈ L.faces,∀ v w : Vertex L,v.val ∈ s → w.val ∈ s →
    colour v = colour w → v = w
  extend : ∀ s ∈ L.faces,∀ j,∃ t ∈ L.faces,s ⊆ t ∧ ∃ v : Vertex L,v.val ∈ t ∧ colour v = j

theorem Balanced.disjoint (B : Balanced L k) (v w : Vertex L)
    (hc : B.colour v = B.colour w) (hne : v ≠ w) :
    Disjoint (vertexStar L v) (vertexStar L w) := by
  rw [disjoint_left]
  intro x hv hw
  obtain ⟨s,hs,hxs⟩ := x.property
  apply hne
  apply B.proper s hs v w _ _ hc
  · by_contra hn
    exact (hv _ (Finset.mem_singleton_self _)).ne' (hxs.2.1 _ hn)
  · by_contra hn
    exact (hw _ (Finset.mem_singleton_self _)).ne' (hxs.2.1 _ hn)

variable (T : Triangulation M ι)

omit [T2Space M] in
theorem infinite_fibre [NoncompactSpace M] (B : Balanced T.complex k) (j : Fin k) :
    Infinite {v : T.Vertex // B.colour v = j} := by
  constructor
  intro hf
  have hfin : {v : T.Vertex | B.colour v = j}.Finite := finite_coe_iff.mp hf
  have hk := hfin.isCompact_biUnion fun v _ ↦ compact_block T.locallyFinite v
  apply noncompact_univ M
  have hu : (⋃ v ∈ {v : T.Vertex | B.colour v = j},block v) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨s,hs,hxs⟩ := x.property
    obtain ⟨t,ht,hst,v,hv,hj⟩ := B.extend s hs j
    refine mem_iUnion₂.mpr ⟨v,hj,mem_iUnion₂.mpr ⟨⟨t,ht⟩,?_,closedFace_mono hst hxs⟩⟩
    exact closedFace_mono (Finset.singleton_subset_iff.mpr hv)
      (barycenter_mem _ (Finset.singleton_nonempty _))
  simpa only [hu,preimage_univ] using T.homeomorph.isCompact_preimage.mpr hk

omit [T2Space M] in
theorem enumerate [NoncompactSpace M] [SigmaCompactSpace M] (B : Balanced T.complex k)
    (j : Fin k) : Nonempty (ℕ ≃ {v : T.Vertex // B.colour v = j}) := by
  have : Countable T.Vertex :=
    countable_univ_iff.mp (T.locallyFinite_openStar.countable_univ T.openStar_nonempty)
  have := infinite_fibre T B j
  obtain ⟨d⟩ := nonempty_denumerable {v : T.Vertex // B.colour v = j}
  exact ⟨(Denumerable.eqv _).symm⟩

omit [T2Space M] in
theorem caps_cover [NormalSpace M] :
    ∃ b : T.Vertex → ℝ,(∀ v,0 < b v ∧ b v ≤ 1) ∧
      ∀ x : M,∃ v,T.homeomorph x ∈ cap v (b v) := by
  obtain ⟨D,hD,hd,hs⟩ := exists_iUnion_eq_closed_subset T.isOpen_openStar
    T.locallyFinite_openStar.point_finite T.iUnion_openStar
  have H (v : T.Vertex) : ∃ b : ℝ,(0 < b ∧ b ≤ 1) ∧ ∀ x ∈ D v,T.homeomorph x ∈ cap v b := by
    have hk := (T.homeomorph.isCompact_preimage.mpr (compact_block T.locallyFinite v)).of_isClosed_subset
      (hd v) ((hs v).trans (preimage_mono (subset_block v)))
    by_cases hn : (D v).Nonempty
    · obtain ⟨y,hy,hm⟩ := hk.exists_isMinOn hn
        (((continuous_apply v.val).comp (continuous_subtypeVal.comp T.homeomorph.continuous))).continuousOn
      obtain ⟨s,_,hy'⟩ := (T.homeomorph y).property
      exact ⟨(T.homeomorph y).val v.val,⟨hs v hy _ (Finset.mem_singleton_self _),
        le_one hy' _⟩,fun _ hx ↦ hm hx⟩
    · exact ⟨1,⟨one_pos,le_rfl⟩,fun x hx ↦ (hn ⟨x,hx⟩).elim⟩
  choose b hb hsub using H
  refine ⟨b,hb,fun x ↦ ?_⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp (show x ∈ ⋃ i,D i by rw [hD]; trivial)
  exact ⟨v,hsub v x hv⟩


/-- The topological conclusion of [GW], Lemma 10, for any given locally finite
balanced triangulation of a noncompact manifold. No smooth compatibility of the
triangulation with the charts is used. -/
theorem colours [ChartedSpace E M] [NormalSpace M] [NoncompactSpace M] [SigmaCompactSpace M]
    (he : 1 < Module.rank ℝ E) (B : Balanced T.complex k) :
    ∃ C : Fin k → Colour M,∀ x,∃ j i,x ∈ (C j).part i := by
  choose b hb hcov using caps_cover T
  let D := fun v : T.Vertex ↦ T.homeomorph ⁻¹' cap v (b v)
  have hs (v : T.Vertex) : D v ⊆ T.openStar v := by
    intro x hx
    simpa [Triangulation.openStar,vertexStar,SimplicialStars.star] using
      (show 0 < (T.homeomorph x).val v.val from (hb v).1.trans_le hx)
  have hN (v : T.Vertex) (W : Set M) (ho : IsOpen W) (hu : IsConnected W) (hd : D v ⊆ W) :
      IsPreconnected (W \ D v) := by
    have hsub : cap v (b v) ⊆ T.homeomorph '' W := by
      intro y hy
      exact ⟨T.homeomorph.symm y,hd (by simpa [D] using hy),T.homeomorph.apply_symm_apply y⟩
    have hh := nonseparating T.locallyFinite v (punctured T he v) (hb v).1 (hb v).2 _
      (T.homeomorph.isOpen_image.mpr ho) (T.homeomorph.isConnected_image.mpr hu) hsub
    simpa only [D,preimage_sdiff,T.homeomorph.injective.preimage_image] using
      T.homeomorph.isPreconnected_preimage.mpr hh
  let e := fun j ↦ Classical.choice (enumerate T B j)
  let f := fun j i ↦ (e j i).val
  have hin (j) : Injective (f j) := Subtype.val_injective.comp (e j).injective
  let C : Fin k → Colour M := fun j ↦ {
    part := fun i ↦ D (f j i)
    compact := fun i ↦ T.homeomorph.isCompact_preimage.mpr
      (compact_cap T.locallyFinite _ (hb _).1)
    connected := fun i ↦ T.homeomorph.isConnected_preimage.mpr
      (connected_cap _ (hb _).1 (hb _).2)
    separate := by
      intro a c h
      have hcol : B.colour (f j a) = B.colour (f j c) :=
        (e j a).property.trans (e j c).property.symm
      exact ((B.disjoint _ _ hcol ((hin j).ne h)).preimage T.homeomorph).mono (hs _) (hs _)
    finite := by
      intro K h
      exact ((T.finite_stars_meeting_compact h).preimage (hin j).injOn).subset
        (fun i hi ↦ hi.mono (inter_subset_inter (hs _) Subset.rfl))
    nonseparating := fun i ↦ hN (f j i)
  }
  refine ⟨C,fun x ↦ ?_⟩
  obtain ⟨v,hv⟩ := hcov x
  obtain ⟨i,hi⟩ := (e (B.colour v)).surjective ⟨v,rfl⟩
  refine ⟨B.colour v,i,?_⟩
  change x ∈ D ((e _ i).val)
  rw [hi]
  exact hv


section Subdivision

variable {α : Type*} {P : PreAbstractSimplicialComplex α}

/-- Simplices in the barycentric subdivision are nonempty inclusion chains. -/
def subdivision (P : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex P.faces where
  faces := {s | s.Nonempty ∧ ∀ x ∈ s,∀ y ∈ s,x.val ⊆ y.val ∨ y.val ⊆ x.val}
  isRelLowerSet_faces := fun _ h ↦ ⟨h.1, fun _ hs hn ↦
    ⟨hn,fun x hx y hy ↦ h.2 x (hs hx) y (hs hy)⟩⟩

/-- Every simplex is contained in an n-simplex. -/
def Pure (P : PreAbstractSimplicialComplex α) (n : ℕ) : Prop :=
  ∀ s ∈ P.faces,∃ t ∈ P.faces,s ⊆ t ∧ t.card = n+1

theorem chain_le {s t : Finset α} (hc : s ⊆ t ∨ t ⊆ s) (h : s.card ≤ t.card) :
    s ⊆ t := hc.elim id fun hs ↦ (Finset.eq_of_subset_of_card_le hs h).symm.subset

theorem insert_size {s : Finset (Finset α)} {t : Finset α}
    (ht : ∀ a ∈ s,a ⊆ t) (hc : ∀ a ∈ s,∀ b ∈ s,a ⊆ b ∨ b ⊆ a)
    (j : ℕ) (hj : j ≤ t.card) :
    ∃ u : Finset α,u ⊆ t ∧ u.card = j ∧ ∀ a ∈ s,u ⊆ a ∨ a ⊆ u := by
  let r : Finset (Finset α) := insert ∅ (insert t s)
  have hchain : ∀ a ∈ r,∀ b ∈ r,a ⊆ b ∨ b ⊆ a := by
    simp only [r,Finset.mem_insert]
    rintro a (rfl|rfl|ha) b (rfl|rfl|hb) <;>
      first | exact Or.inl (Finset.empty_subset _) | exact Or.inr (Finset.empty_subset _) |
        exact Or.inl (Finset.Subset.refl _) | exact Or.inl (ht a ha) |
        exact Or.inr (ht b hb) | exact hc a ha b hb
  have ht' : t ∈ r := by simp [r]
  obtain ⟨a,ha,ha'⟩ :=
    (r.filter (fun u ↦ u.card ≤ j)).exists_max_image Finset.card ⟨∅,by simp [r]⟩
  obtain ⟨b,hb,hb'⟩ :=
    (r.filter (fun u ↦ j ≤ u.card)).exists_min_image Finset.card
      ⟨t,Finset.mem_filter.mpr ⟨ht',hj⟩⟩
  obtain ⟨ha0,ha1⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb0,hb1⟩ := Finset.mem_filter.mp hb
  obtain ⟨u,hau,hub,hu⟩ := Finset.exists_subsuperset_card_eq
    (chain_le (hchain a ha0 b hb0) (ha1.trans hb1)) ha1 hb1
  refine ⟨u,hub.trans (chain_le (hchain b hb0 t ht')
    (hb' _ (Finset.mem_filter.mpr ⟨ht',hj⟩))),hu,?_⟩
  intro c h
  have h' : c ∈ r := by simp [r,h]
  rcases le_total c.card j with hl|hl
  · exact Or.inr ((chain_le (hchain c h' a ha0)
      (ha' _ (Finset.mem_filter.mpr ⟨h',hl⟩))).trans hau)
  · exact Or.inl (hub.trans (chain_le (hchain b hb0 c h')
      (hb' _ (Finset.mem_filter.mpr ⟨h',hl⟩))))

variable {n : ℕ}

theorem extend_subdivision (hp : Pure P n) (s : Finset P.faces) (hs : s ∈ (subdivision P).faces)
    (j : Fin (n+1)) :
    ∃ v : P.faces,insert v s ∈ (subdivision P).faces ∧ v.val.card = j.val+1 := by
  obtain ⟨a,ha,ha'⟩ := s.exists_max_image (fun i ↦ i.val.card) hs.1
  obtain ⟨t,ht,hat,ht'⟩ := hp _ a.property
  have hu : ∀ b ∈ s.image Subtype.val,b ⊆ t := by
    intro b hb
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    exact (chain_le (hs.2 w hw a ha) (ha' w hw)).trans hat
  have hc : ∀ b ∈ s.image Subtype.val,∀ c ∈ s.image Subtype.val,b ⊆ c ∨ c ⊆ b := by
    intro b hb c hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact hs.2 w hw z hz
  obtain ⟨u,hut,hsize,hcomp⟩ := insert_size hu hc (j.val+1) (by rw [ht']; exact j.isLt)
  have huf := (P.isRelLowerSet_faces ht).2 hut (Finset.card_pos.mp (by rw [hsize]; omega))
  refine ⟨⟨u,huf⟩,⟨Finset.insert_nonempty _ _,?_⟩,hsize⟩
  intro b hb c hx
  rcases Finset.mem_insert.mp hb with rfl|hb <;> rcases Finset.mem_insert.mp hx with rfl|hx
  · exact Or.inl (Finset.Subset.refl _)
  · exact hcomp _ (Finset.mem_image_of_mem _ hx)
  · exact (hcomp _ (Finset.mem_image_of_mem _ hb)).symm
  · exact hs.2 b hb c hx

/-- Colour the barycentre of an i-face by i. -/
def subdivision_balanced (hp : Pure P n) : Balanced (subdivision P) (n+1) where
  colour := fun v ↦ ⟨v.val.val.card - 1,by
    obtain ⟨t,_,ht,he⟩ := hp _ v.val.property
    have := Finset.card_le_card ht
    omega⟩
  proper := by
    intro s hs v w hv hw h
    have hv' := Finset.card_pos.mpr (P.isRelLowerSet_faces v.val.property).1
    have hw' := Finset.card_pos.mpr (P.isRelLowerSet_faces w.val.property).1
    have h' : v.val.val.card - 1 = w.val.val.card - 1 := congrArg Fin.val h
    have h'' : v.val.val.card = w.val.val.card := by omega
    exact Subtype.ext (Subtype.ext (Finset.eq_of_subset_of_card_le
      (chain_le (hs.2 _ hv _ hw) h''.le) h''.ge))
  extend := by
    intro s hs j
    obtain ⟨v,hv,hj⟩ := extend_subdivision hp s hs j
    have hx := ((subdivision P).isRelLowerSet_faces hv).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v s)) (Finset.singleton_nonempty v)
    refine ⟨insert v s,hv,Finset.subset_insert v s,⟨v,hx⟩,Finset.mem_insert_self _ _,Fin.ext ?_⟩
    change v.val.card - 1 = j.val
    omega

end Subdivision

end Stars

open EllipticLocal CoordinatePDE Stars

variable {n m : ℕ} [ChartedSpace (Chart n) M] [PreconnectedSpace M] [NoncompactSpace M]
  [SecondCountableTopology M] [IsManifold 𝓘(ℝ,Chart n) ∞ M]

/-- I.8.66 conditional only on the scalar local and approximation statements
and a locally finite triangulation presented in barycentric subdivision.
No colouring or separation property is required of the input. -/
theorem ScalarEquation.embedding_of_triangulation (Q : ScalarEquation M n m)
    (hn : 2 ≤ n) (hr : Q.kernel.Runge) (hl : Q.kernel.LocalDirections)
    {α : Type*} {P : PreAbstractSimplicialComplex α} (hp : Stars.Pure P n)
    (e : M ≃ₜ realization (subdivision P)) (hf : LocallyFinite (closedFaceIn (subdivision P))) :
    ∃ f : M → Fin (2*n+1) → ℝ,IsProperMap f ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ,Chart n) 𝓘(ℝ,Fin (2*n+1) → ℝ) ∞ f ∧
      ∀ i,ContMDiff 𝓘(ℝ,Chart n) 𝓘(ℝ,ℝ) ∞ (fun x ↦ f x i) ∧
        ∀ a : M,∀ y ∈ (chartAt (Chart n) a).target,
          runSystem (Q.op a) (fun _ z ↦ (f ((chartAt (Chart n) a).symm z) i : ℂ)) 0 y = 0 := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Chart n) M
  let T : Triangulation M P.faces := ⟨subdivision P,e,hf⟩
  obtain ⟨C,hC⟩ := colours T (EllipticKernel.chart_rank hn) (subdivision_balanced hp)
  exact Q.embedding hn hr hl C hC

end ANNS.GreeneWu
