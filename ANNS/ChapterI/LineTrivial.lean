module

public import ANNS.ChapterI.LinePathLog
public import ANNS.ChapterI.LineMetrizable

/-! # Triviality of arbitrary complex line bundles over contractible open sets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.LineClass

open unitInterval CousinData
variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {c : Cocycle ι X ℂˣ} {F : Y → X} {V W : Set Y} {u v : ι → Y → ℂˣ}
open TopologicalSpace

theorem partition [MetrizableSpace Y] {O : κ → Set Y} (ho : ∀ i,IsOpen (O i))
    (h : ∀ y,∃ i,y ∈ O i) : ∃ ρ : PartitionOfUnity κ Y, ρ.IsSubordinate O := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  exact PartitionOfUnity.exists_isSubordinate isClosed_univ O ho (fun y _ ↦ mem_iUnion.mpr (h y))

theorem glue_final {H : I × Y → X} (he : ∀ y,H (1,y) = F y)
    {O : κ → Set Y} (ho : ∀ i,IsOpen (O i)) (hc : ∀ y,∃ i,y ∈ O i)
    {s : κ → ι → I × Y → ℂˣ} (hs : ∀ i,Frame c H (univ ×ˢ O i) (s i))
    {d : κ → Y → ℂˣ} (hd : ∀ i,ContinuousOn (d i) (O i))
    (hr : ∀ i j y,y ∈ O i → y ∈ O j → d i y / d j y = ratio c H (s i) (s j) (1,y)) :
    ∃ u,Frame c F univ u := by
  let t (j : ι) (i : κ) (y : Y) := s i j (1,y) / d i y
  let u (j : ι) (y : Y) := t j (hc y).choose y
  have eq (j i y) (hy : y ∈ O i) (hj : F y ∈ c.U j) : u j y = t j i y := by
    let k := (hc y).choose
    have hk : y ∈ O k := (hc y).choose_spec
    have e := hr k i y hk hy
    rw [ratio_eq (hs k) (hs i) ⟨trivial,hk⟩ ⟨trivial,hy⟩ (i := j) (by rwa [he])] at e
    change s k j (1,y) / d k y = s i j (1,y) / d i y
    rw [div_eq_div_iff_mul_eq_mul] at e ⊢
    exact e.symm.trans (mul_comm _ _)
  refine ⟨u,?_,?_⟩
  · intro j
    apply continuousOn_of_locally_continuousOn
    intro y hy
    obtain ⟨i,hi⟩ := hc y
    refine ⟨O i,ho i,hi,?_⟩
    have h : ContinuousOn (fun y ↦ s i j (1,y)) ((univ ∩ F ⁻¹' c.U j) ∩ O i) := by
      apply ((hs i).cont j).comp (continuous_const.prodMk continuous_id).continuousOn
      intro y hy
      exact ⟨⟨trivial,hy.2⟩,show H (1,y) ∈ c.U j by rw [he];exact hy.1.2⟩
    exact (h.div' ((hd i).mono inter_subset_right)).congr (fun y hy ↦ eq j i y hy.2 hy.1.2)
  · intro i j y _ hi hj
    obtain ⟨k,hk⟩ := hc y
    rw [eq i k y hk hi,eq j k y hk hj]
    have e := (hs k).compat i j (1,y) ⟨trivial,hk⟩ (by rwa [he]) (by rwa [he])
    rw [he] at e
    unfold t
    rw [e,mul_div_assoc]

/-- Triviality is a conclusion. No assumption on the bundle's atlas
or the local path structure of the parameter space is needed. -/
theorem trivial_frame [MetrizableSpace Y] [ContractibleSpace Y]
    (c : Cocycle ι X ℂˣ) (hF : Continuous F) : ∃ u,Frame c F univ u := by
  obtain ⟨b,H,hH,h₀,h₁⟩ := contract Y
  obtain ⟨j,hj⟩ := c.cover (F b)
  have h := hF.comp hH
  choose O ho hO s hs hz using fun y ↦ local_frame c h (fun z ↦ congrArg F (h₀ z)) j hj y
  obtain ⟨ρ,hρ⟩ := partition ho (fun y ↦ ⟨y,hO y⟩)
  obtain ⟨_,ha,he,hr⟩ := path_logs h hs
    (fun i k l y ↦ (hz i l y).trans (hz k l y).symm)
  obtain ⟨a,hc,hd⟩ := split_additive ho hρ ha he
  apply glue_final (H := F ∘ H) (fun y ↦ congrArg F (h₁ y)) ho (fun y ↦ ⟨y,hO y⟩) hs
    (d := fun i ↦ Exp ∘ a i) (fun i ↦ continuous_Exp.comp_continuousOn (hc i))
  intro i k y hi hk
  rw [comp_apply,comp_apply,← exp_sub,hd i k y hi hk,hr i k y hi hk]

theorem frame_on [MetrizableSpace X] (c : Cocycle ι X ℂˣ)
    (V : Set X) [ContractibleSpace V] : ∃ u,Frame c id V u := by
  obtain ⟨u,hu⟩ := trivial_frame c (F := (Subtype.val : V → X)) continuous_subtypeVal
  let v := fun i (x : X) ↦ if h : x ∈ V then u i ⟨x,h⟩ else 1
  refine ⟨v,?_,?_⟩
  · intro i
    rw [continuousOn_iff_continuous_domRestrict]
    let r : ↥(V ∩ id ⁻¹' c.U i) → V := fun z ↦ ⟨z.val,z.property.1⟩
    have h := (hu.cont i).comp_continuous (f := r) (by unfold r;fun_prop)
      (fun z ↦ ⟨trivial,z.property.2⟩)
    have e : (V ∩ id ⁻¹' c.U i).domRestrict (v i) = u i ∘ r := funext fun z ↦
      dite_eq_left z.property.1
    rw [e];exact h
  · intro i j y hy hi hj
    simp only [v,dite_eq_left hy]
    exact hu.compat _ _ ⟨y,hy⟩ trivial hi hj

end ANNS.LineClass
