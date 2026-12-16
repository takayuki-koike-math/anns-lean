module

public import Oka.PrimeCoherence

/-! Combine two dense pieces separated from the opposite analytic sets. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {S T A B Z X : Set V} {a : V} {f : V → ℂ}

structure Piece (S A : Set V) (a : V) : Prop where
  space : AnalyticSetAt A a
  dense : DensePart S A a
  coherent : CoherentAt S a

theorem analytic_empty (a : V) : AnalyticSetAt ∅ a :=
  ⟨1,fun _ _ => 1,fun _ => analyticAt_const,by simp⟩

theorem Piece.empty (a : V) : Piece ∅ ∅ a := by
  refine ⟨analytic_empty _,⟨by simp,by simp [DenseAlong],by simpa using analytic_empty a⟩,?_,?_⟩
  · refine ⟨Fin 0,inferInstance,fun _ _ => 0,fun _ => weak_of_analytic _ analyticAt_const,
      Eventually.of_forall fun q f _ => ⟨fun _ _ => 0,fun _ => analyticAt_const,by simp⟩⟩
  · intro I _ f _
    simp only [notMem_empty,false_implies]
    exact Restricts.trivial _

theorem Piece.local_off (H : Piece S A a) (K : Piece T B a)
    (h : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ B) :
    ∀ᶠ z in 𝓝 a, z ∈ S →
      (z ∈ smooth (A ∪ B)) ∧ ∀ᶠ w in 𝓝 z, w ∉ T := by
  filter_upwards [H.dense.sub,h,analytic_near K.space,K.dense.sub.eventually_nhds]
    with z hz hs hb ht hzs
  have he := analytic_away hb (hs hzs)
  exact ⟨smooth_congr (he.mono fun _ hw => (or_iff_left hw).symm) (hz hzs),
    (he.and ht).mono fun _ hw h' => hw.1 (hw.2 h').1⟩

theorem Piece.dense_union (H : Piece S A a) (K : Piece T B a)
    (h : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ B) (k : ∀ᶠ z in 𝓝 a, z ∈ T → z ∉ A) :
    DensePart (S ∪ T) (A ∪ B) a := by
  refine ⟨?_,?_,analytic_congr (image_union H.dense.exceptional K.dense.exceptional) ?_⟩
  · filter_upwards [H.local_off K h,K.local_off H k] with z hz hw hs
    rcases hs with hs|ht
    · exact (hz hs).1
    · rw [union_comm]
      exact (hw ht).1
  · filter_upwards [H.dense.dense,K.dense.dense] with z hz hw hs
    rcases hs with hs|ht
    · exact (hz hs).mono (fun _ hx => Or.inl hx)
    · exact (hw ht).mono (fun _ hx => Or.inr hx)
  · filter_upwards [h,k] with z hz hw
    simp only [mem_union,Set.mem_sdiff]
    tauto

theorem join_weak (hs : ∀ᶠ z in 𝓝 a, z ∈ S → ∀ᶠ w in 𝓝 z, w ∉ T)
    (ht : ∀ᶠ z in 𝓝 a, z ∈ T → ∀ᶠ w in 𝓝 z, w ∉ S)
    (hf : WeakGerm S a f) (hg : WeakGerm T a f) : WeakGerm (S ∪ T) a f := by
  obtain ⟨M,hm,hf⟩ := hf
  obtain ⟨N,hn,hg⟩ := hg
  refine ⟨max M N,hm.trans (le_max_left _ _),?_⟩
  filter_upwards [hs,ht,hf,hg] with z hzs hzt hzf hzg h
  rcases h with h|h
  · obtain ⟨⟨u,hu,hue⟩,hb⟩ := hzf h
    refine ⟨⟨u,hu,?_⟩,le_max_of_le_left hb⟩
    filter_upwards [hue,hzs h] with w hw hw' h' using hw (h'.resolve_right hw')
  · obtain ⟨⟨u,hu,hue⟩,hb⟩ := hzg h
    refine ⟨⟨u,hu,?_⟩,le_max_of_le_right hb⟩
    filter_upwards [hue,hzt h] with w hw hw' h' using hw (h'.resolve_left hw')

theorem disjoint_uniform (hs : ∀ᶠ z in 𝓝 a, z ∈ S → ∀ᶠ w in 𝓝 z, w ∉ T)
    (ht : ∀ᶠ z in 𝓝 a, z ∈ T → ∀ᶠ w in 𝓝 z, w ∉ S)
    (h : Uniform S a) (k : Uniform T a) : Uniform (S ∪ T) a := by
  obtain ⟨I,_,F,hF,hGen⟩ := h
  obtain ⟨J,_,G,hG,kGen⟩ := k
  let L : I ⊕ J → V → ℂ := Sum.elim
    (fun i z => if z ∈ S then F i z else 0) (fun j z => if z ∈ S then 0 else G j z)
  have he : ∀ᶠ z in 𝓝 a, z ∈ T → z ∉ S := ht.mono fun _ hz h' => (hz h').self_of_nhds
  refine ⟨I ⊕ J,inferInstance,L,?_,?_⟩
  · intro i
    apply join_weak hs ht
    · cases i with
      | inl i => exact (hF i).congr (Eventually.of_forall fun _ h => (ite_eq_left h).symm)
      | inr j =>
        exact (weak_of_analytic _ (p := a) (f := fun _ => 0) analyticAt_const).congr
          (Eventually.of_forall fun _ h => (ite_eq_left h).symm)
    · cases i with
      | inl i => exact (weak_of_analytic _ (p := a) (f := fun _ => 0) analyticAt_const).congr (he.mono fun _ h ht => (ite_eq_right (h ht)).symm)
      | inr j => exact (hG j).congr (he.mono fun _ h ht => (ite_eq_right (h ht)).symm)
  · filter_upwards [hGen,kGen,he.eventually_nhds] with q hq kq hqe f hf
    obtain ⟨b,hb,hbe⟩ := hq f (hf.restrict (Eventually.of_forall fun _ => Or.inl))
    obtain ⟨c,hc,hce⟩ := kq f (hf.restrict (Eventually.of_forall fun _ => Or.inr))
    refine ⟨Sum.elim b c,by rintro (i|j); exact hb i; exact hc j,?_⟩
    filter_upwards [hbe,hce,hqe] with z hz hw hne hs'
    rw [Fintype.sum_sum_type]
    rcases hs' with h'|h'
    · simpa [L,h'] using hz h'
    · simpa [L,hne h'] using hw h'

theorem union_relations (h : Relations S a) (k : Relations T a) :
    Relations (S ∪ T) a := by
  intro I _ F hF
  have hs := h F fun i => (hF i).restrict (Eventually.of_forall fun _ => Or.inl)
  have ht := k F fun i => (hF i).restrict (Eventually.of_forall fun _ => Or.inr)
  exact (hs.and ht).congr (fun _ _ => or_imp.symm)

theorem Piece.union (H : Piece S A a) (K : Piece T B a)
    (h : ∀ᶠ z in 𝓝 a, z ∈ S → z ∉ B) (k : ∀ᶠ z in 𝓝 a, z ∈ T → z ∉ A) :
    Piece (S ∪ T) (A ∪ B) a :=
  ⟨image_union H.space K.space,H.dense_union K h k,
    disjoint_uniform ((H.local_off K h).mono fun _ hz hs => (hz hs).2)
      ((K.local_off H k).mono fun _ hz hs => (hz hs).2) H.coherent.1 K.coherent.1,
    union_relations H.coherent.2 K.coherent.2⟩

end Oka.Third
