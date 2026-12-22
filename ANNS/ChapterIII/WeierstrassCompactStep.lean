module

public import ANNS.ChapterIII.WeierstrassWallBox
public import ANNS.ChapterIII.WeierstrassRelativeSigns

/-! # Simultaneous subdivision of the boxes and all their walls -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {k : ℕ} {R : Space k → Space k → Prop}
    {K D : Set (Space k)} {ι : Type} {T : Triangulation D ι}

theorem WallBox.controls (B : WallBox R)
    (h : ∀ {x y : D}, Shared T x y →
      (x.val.1 ∈ ball B.p.1 B.r ↔ y.val.1 ∈ ball B.p.1 B.r) ∧
      (∀ j, (B.W j).hit x.val → (B.W j).hit y.val) ∧
      ((flatWall k (B.p.2-B.r)).hit x.val → (flatWall k (B.p.2-B.r)).hit y.val) ∧
      ((flatWall k (B.p.2+B.r)).hit x.val → (flatWall k (B.p.2+B.r)).hit y.val)) :
    ∀ {x y : D}, Shared T x y → x.val ∈ ball B.p B.r → R x.val y.val := by
  let A := (Subtype.val : D → Space k) ⁻¹' ball B.p B.r
  have hs (c : ℝ) (hh : ∀ {x y : D}, Shared T x y →
      (flatWall k c).hit x.val → (flatWall k c).hit y.val) {x y : D} (e : Shared T x y) :
      MatchSign (x.val.2-c) (y.val.2-c) := by
    let f (z : D) := z.val.2 - c
    have hc : Continuous f := (continuous_snd.comp continuous_subtypeVal).sub continuous_const
    have ho : OnFaces T {z | f z = 0} :=
      ⟨isClosed_eq hc continuous_const,fun hx hv => (hit_level _ _).mp
        (hh hx ((hit_level _ _).mpr hv))⟩
    exact sign_on_faces hc ho e
  have ha : ∀ {x y : D}, Shared T x y → x ∈ A → y ∈ A := by
    intro x y e hx
    have hl := hs (B.p.2-B.r) (fun e' => (h e').2.2.1) e
    have hu := hs (B.p.2+B.r) (fun e' => (h e').2.2.2) e
    change x.val ∈ ball B.p B.r at hx
    change y.val ∈ ball B.p B.r
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hx ⊢
    refine ⟨(h e).1.mp hx.1,?_,?_⟩
    · have ht : ¬ y.val.2 - (B.p.2-B.r) ≤ 0 := fun hle =>
        (show ¬ x.val.2 - (B.p.2-B.r) ≤ 0 by linarith [hx.2.1]) (hl.2.mpr hle)
      linarith
    have ht := hu.1.mp (by linarith [hx.2.2])
    linarith
  intro x y e hx
  apply B.rule _ hx _ (ha e hx)
  intro j
  have hc : ContinuousOn (fun z : D => B.F j z.val) A :=
    (B.cont j).comp continuous_subtypeVal.continuousOn fun _ h' => h'
  exact relative_sign (T := T) hc ha (fun {u v} e' hu =>
    B.keep j u.val hu v.val (ha e' hu) ((h e').2.1 j)) e hx

theorem vertical_step (ih : CompactRules (Base k)) (hk : IsCompact K)
    (h : ∀ x ∈ K, VerticalRule x R) :
    ∃ D : Set (Space k), IsOpen D ∧ K ⊆ D ∧
      ∃ ι : Type, ∃ T : Triangulation D ι, ∀ {x y : D}, Shared T x y → R x.val y.val := by
  choose B hb using fun x : K => (h x.val x.property).box
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun u => ball (B u).p (B u).r)
    (fun _ => isOpen_ball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hb _⟩)
  let C (u : ↥s) := B u.val
  let _ : ∀ u, Finite (C u).J := fun u => (C u).finite
  let I := Σ u, (C u).J ⊕ Bool
  let W : I → Wall k := fun p => Sum.elim (C p.1).W
    (fun b => flatWall k ((C p.1).p.2 + if b then (C p.1).r else -(C p.1).r)) p.2
  let Q (u : ↥s) (y z : Base k) :=
    y ∈ ball (C u).p.1 (C u).r ↔ z ∈ ball (C u).p.1 (C u).r
  obtain ⟨V,hv,hkv,κ,T,ht⟩ := ih.walls hk
    (R := fun y z => ∀ i, Q i y z) (fun x => Rule.all (P := Q)
      (fun i => ball_rule _ (C i).hr x)) W
  let U := ⋃ i, ball (C i).p (C i).r
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_ball
  have hU : K ⊆ U := by
    intro x hx
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨u,hu⟩,hx'⟩
  have keep (i : ↥s) {x y : V} (hxy : Shared T x y)
      (hx : x.val ∈ ball (C i).p (C i).r) : R x.val y.val := by
    refine (C i).controls (T := T) ?_ hxy hx
    intro a b e
    refine ⟨(ht e).1 i,fun j => (ht e).2 ⟨i,.inl j⟩,?_,(ht e).2 ⟨i,.inr true⟩⟩
    rw [sub_eq_add_neg]
    exact (ht e).2 ⟨i,.inr false⟩
  let j : ↥(V ∩ U) → V := Set.inclusion inter_subset_left
  have hj : IsOpenEmbedding j :=
    open_factor IsEmbedding.subtypeVal (hv.inter ho).isOpenEmbedding_subtypeVal
  obtain ⟨τ,S,hS⟩ := restrict_open hj T
  refine ⟨_,hv.inter ho,subset_inter hkv hU,τ,S,?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property.2
  exact keep i (hS hxy) hi

theorem compact_step (ih : CompactRules (Base k)) : CompactRules (Space k) := by
  intro L hl P hp
  obtain ⟨e,he⟩ := regularize hl hp
  have hc : IsCompact (e ⁻¹' L) := e.isProperMap.isCompact_preimage hl
  obtain ⟨D,ho,hs,ι,T,ht⟩ := vertical_step (R := fun x y => P (e x) (e y)) ih hc he
  let V := e.symm ⁻¹' D
  let f : ↥V ≃ₜ ↥D := e.symm.subtype fun _ => Iff.rfl
  refine ⟨_,ho.preimage e.symm.continuous,?_,ι,along f T,?_⟩
  · intro y hy
    exact hs (show e (e.symm y) ∈ L by rwa [e.apply_symm_apply])
  intro x y hxy
  have h' : P (e (e.symm x.val)) (e (e.symm y.val)) := ht (x := f x) (y := f y) hxy
  rwa [e.apply_symm_apply,e.apply_symm_apply] at h'

theorem compact_rules_base (k : ℕ) : CompactRules (Base k) := by
  induction k with
  | zero =>
    intro K _ R hr
    obtain ⟨κ,⟨T⟩⟩ := normed_open (isOpen_interior : IsOpen (interior K))
    have ho : IsOpen K := isOpen_discrete _
    refine ⟨_,isOpen_interior,ho.interior_eq.ge,κ,T,?_⟩
    intro x y _
    obtain ⟨J,t,f,D,_,hD,he⟩ := hr x.val (interior_subset x.property)
    rw [Subsingleton.elim y x]
    exact he _ (mem_of_mem_nhds hD) _ (mem_of_mem_nhds hD) fun _ => ⟨Iff.rfl,Iff.rfl⟩
  | succ k ih =>
    exact (compact_step ih).transfer (ContinuousLinearEquiv.ofFinrankEq (by
      simp [Space,Base,Module.finrank_prod]))

theorem compact_rules (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : CompactRules E :=
  (compact_rules_base (Module.finrank ℝ E)).transfer
    (ContinuousLinearEquiv.ofFinrankEq (by simp [Base]))

end ANNS.ChapterIII.Triangulations.WeierstrassLift
