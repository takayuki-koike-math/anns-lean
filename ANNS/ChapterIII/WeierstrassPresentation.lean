module

public import ANNS.ChapterIII.WeierstrassCompactAtlas

/-! # Compact models with membership constant on connected analytic sign strata -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical
open Set Topology Filter ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

open CWBridge
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

variable {E F X : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {g : X → F}

/-- A test of image membership on preconnected parameter spaces. -/
def Presented (f : X → E) : Prop :=
  IsEmbedding f ∧ ∃ P : E → E → Prop, (∀ x, Rule (f x) P) ∧
    ∀ (Y : Type) [TopologicalSpace Y] [PreconnectedSpace Y] (v : Y → E), Continuous v →
      (∀ y z, P (v y) (v z)) → ∀ y z, v y ∈ range f → v z ∈ range f

theorem Presented.basic (he : IsEmbedding f)
    (hp : ∀ x, Rule (f x) (fun y z => y ∈ range f ↔ z ∈ range f)) : Presented f :=
  ⟨he,_,hp,fun _ _ _ _ _ h y z => (h y z).mp⟩

theorem Presented.extend (h : Presented f) (hg : Continuous g)
    {Q : E × F → E × F → Prop} (hq : ∀ x, Rule (f x,g x) Q)
    (hstep : ∀ (Y : Type) [TopologicalSpace Y] [PreconnectedSpace Y]
      (u : Y → X) (v : Y → F), Continuous u → Continuous v →
      (∀ y z, Q (f (u y),v y) (f (u z),v z)) → ∀ y z, v y = g (u y) → v z = g (u z)) :
    Presented (fun x => (f x,g x)) := by
  obtain ⟨hf,P,hp,ht⟩ := h
  have hi : IsEmbedding (fun x => (f x,g x)) :=
    IsEmbedding.of_comp (hf.continuous.prodMk hg) continuous_fst hf
  let P' (y z : E × F) := P y.1 z.1 ∧ Q y z
  have hr (x) : Rule (f x,g x) P' :=
    (Rule.comp ((ContinuousLinearMap.fst ℝ E F).analyticAt _) (hp x)).and (hq x)
  refine ⟨hi,P',hr,?_⟩
  intro Y _ _ v hv he y z hy
  obtain ⟨x,hx⟩ := hy
  let w := Prod.fst ∘ v
  have hw : Continuous w := continuous_fst.comp hv
  have hw' : ∀ t, w t ∈ range f :=
    fun t => ht Y w hw (fun a b => (he a b).1) y t ⟨x,congrArg Prod.fst hx⟩
  let u (t : Y) := hf.toHomeomorph.symm ⟨w t,hw' t⟩
  have hu : Continuous u := hf.toHomeomorph.symm.continuous.comp (hw.subtype_mk hw')
  have hu' (t : Y) : f (u t) = (v t).1 :=
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨w t,hw' t⟩)
  have eq (t : Y) : (f (u t),(v t).2) = v t := Prod.ext (hu' t) rfl
  have hm : (v z).2 = g (u z) := by
    apply hstep Y u (fun t => (v t).2) hu (continuous_snd.comp hv) _ y z
    · rw [show u y = x from hf.injective ((hu' _).trans (congrArg Prod.fst hx).symm)]
      exact (congrArg Prod.snd hx).symm
    intro a b
    rw [eq,eq]
    exact (he a b).2
  exact ⟨u z,Prod.ext (hu' z) hm.symm⟩

theorem Presented.graph (h : Presented f) (hg : Continuous g) {A : E → F}
    (he : ∀ x, g x = A (f x))
    (hr : ∀ x, Rule (f x,g x) (fun y z : E × F => y.2 = A y.1 ↔ z.2 = A z.1)) :
    Presented (fun x => (f x,g x)) := by
  refine h.extend hg hr ?_
  intro Y _ _ u v _ _ hp y z e
  rw [he]
  exact (hp y z).mp (e.trans (he _))

theorem Presented.cells [CompactSpace X] [FiniteDimensional ℝ E] {R : X → X → Prop}
    (h : Presented f) {Q : E → E → Prop} (hq : ∀ x, Rule (f x) Q)
    (hr : ∀ x y, Q (f x) (f y) → R x y) :
    ∃ κ : Type, ∃ T : Triangulation X κ, ∀ {x y}, Shared T x y → R x y := by
  obtain ⟨hf,P,hp,ht⟩ := h
  obtain ⟨D,_,hd,ι,T,he⟩ := compact_rules E _ (isCompact_range hf.continuous)
    (fun y z => P y z ∧ Q y z) (by rintro _ ⟨x,rfl⟩; exact (hp x).and (hq x))
  let j : X → D := fun x => ⟨f x,hd (mem_range_self x)⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp (hf.continuous.subtype_mk _) continuous_subtypeVal hf
  have hc : OnFaces T (range j) := by
    refine ⟨(isCompact_range hj.continuous).isClosed,?_⟩
    rintro x y ⟨s,hx,hy⟩ ⟨u,rfl⟩
    let A := stratum T s
    let _ : PreconnectedSpace A :=
      isPreconnected_iff_preconnectedSpace.mp (FiniteLift.stratum_preconnected (hx.mem (T.homeomorph (j u)).property))
    let v (p : A) := p.val.val
    obtain ⟨w,hw⟩ := ht A v (continuous_subtypeVal.comp continuous_subtypeVal)
      (fun p q => (he ⟨s,p.property,q.property⟩).1) ⟨j u,hx⟩ ⟨y,hy⟩ ⟨u,rfl⟩
    exact ⟨w,Subtype.ext hw⟩
  obtain ⟨U,hu⟩ := hc.embedded_cells hj
  exact ⟨_,U,fun e => hr _ _ (he (hu e)).2⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
