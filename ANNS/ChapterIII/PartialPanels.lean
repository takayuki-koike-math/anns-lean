module

public import ANNS.ChapterIII.PartialExpand
public import ANNS.ChapterIII.PartialRecover

/-! # Relative subdivision with labels given by actual barycenters -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {D : Set ι}


open Descent

variable [Nonempty X] (T : Triangulation X ι)

def mark (s : Finset ι) : X :=
  if hs : s ∈ T.complex.faces then
    T.homeomorph.symm ⟨_,s,hs,barycenter_mem _ (T.complex.isRelLowerSet_faces hs).1⟩
  else Classical.arbitrary X

theorem mark_value (hs : s ∈ T.complex.faces) :
    (T.homeomorph (mark T s)).val = barycenter s := by
  rw [mark,dite_eq_left hs,Homeomorph.apply_symm_apply]

theorem mark_carried (hs : s ∈ T.complex.faces) :
    Carried (T.homeomorph (mark T s)).val s := by
  rw [mark_value T hs]
  have hn := (T.complex.isRelLowerSet_faces hs).1
  exact ⟨barycenter_mem _ hn,fun _ hi => barycenter_pos hn hi⟩

theorem mark_inj : InjOn (mark T) T.complex.faces := by
  intro s hs t ht he
  have h := mark_carried T hs
  rw [he] at h
  exact h.unique (mark_carried T ht)

theorem push_inj (ha : ∀ t ∈ σ, t ∈ T.complex.faces)
    (hb : ∀ t ∈ τ, t ∈ T.complex.faces)
    (hw : w ∈ closedFace σ) (hz : z ∈ closedFace τ)
    (he : push (mark T) σ w = push (mark T) τ z) : w = z := by
  have hu : InjOn (mark T) (σ ∪ τ : Finset (Finset ι)) := (mark_inj T).mono (by
    intro a ha'
    exact (Finset.mem_union.mp ha').elim (ha a) (hb a))
  rw [push_subset (t := σ ∪ τ) Finset.subset_union_left hw,
    push_subset (t := σ ∪ τ) Finset.subset_union_right hz] at he
  funext a
  by_cases h : a ∈ σ ∪ τ
  · exact (push_value hu h).symm.trans ((congrFun he _).trans (push_value hu h))
  simp only [Finset.mem_union,not_or] at h
  exact (hw.2.1 _ h.1).trans (hz.2.1 _ h.2).symm

variable (D : Set ι)

def Panels := {σ : Finset (Finset ι) |
  Flag D σ ∧ ∃ t ∈ T.complex.faces, ∀ s ∈ σ, s ⊆ t}

def parent (p : Panels T D) : T.complex.faces := ⟨_,p.property.2.choose_spec.1⟩

omit [Nonempty X] in
theorem child (p : Panels T D) : ∀ s ∈ p.val, s ⊆ (parent T D p).val :=
  p.property.2.choose_spec.2

omit [Nonempty X] in
theorem legal (p : Panels T D) : ∀ s ∈ p.val, s ∈ T.complex.faces :=
  fun _ h => (T.complex.isRelLowerSet_faces (parent T D p).property).2
    (child T D p _ h) (p.property.1.ne _ h)

theorem good_mark (p : Panels T D) : InjOn (mark T) p.val :=
  (mark_inj T).mono (fun _ h => legal T D p _ h)

def point (p : Panels T D) (x : closedFace p.val) : X :=
  T.homeomorph.symm ⟨_,_,(parent T D p).property,p.property.1.face x.property (child T D p)⟩

omit [Nonempty X] in
theorem point_value (p : Panels T D) (x : closedFace p.val) :
    (T.homeomorph (point T D p x)).val = mean p.val x.val := by
  unfold point
  rw [Homeomorph.apply_symm_apply]

omit [Nonempty X] in
theorem continuous_point (p : Panels T D) : Continuous (point T D p) :=
  T.homeomorph.symm.continuous.comp (((mean_continuous p.val).comp continuous_subtypeVal).subtype_mk _)

omit [Nonempty X] in
theorem covers (x : X) : ∃ p z, point T D p z = x := by
  obtain ⟨s,hs,hx⟩ := exists_face (T.homeomorph x).property
  obtain ⟨σ,w,hc,hl,hw,he⟩ := exists_mean D hx
  have hσ : σ ∈ Panels T D := ⟨hc,s,hs,hl⟩
  refine ⟨⟨σ,hσ⟩,⟨w,hw.1⟩,T.homeomorph.injective (Subtype.ext ?_)⟩
  rw [point_value]
  exact he

omit [Nonempty X] in
theorem locally_finite : LocallyFinite (fun p => range (point T D p)) := by
  intro x
  obtain ⟨V,hv,hf⟩ := (T.locallyFinite.preimage_continuous T.homeomorph.continuous) x
  have h := hf.biUnion (t := fun s => (s.val.powerset.powerset : Set (Finset (Finset ι))))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨V,hv,(h.preimage (f := fun p : Panels T D => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨z,rfl⟩,hz⟩
  have hm : point T D p z ∈ patch T (parent T D p).val := by
    change (T.homeomorph (point T D p z)).val ∈ closedFace (parent T D p).val
    rw [point_value]
    exact p.property.1.face z.property (child T D p)
  exact mem_iUnion₂.mpr ⟨parent T D p,⟨_,hm,hz⟩,
    Finset.mem_powerset.mpr (fun _ ht => Finset.mem_powerset.mpr (child T D p _ ht))⟩

def Step (U : Triangulation X X) : Prop :=
  ∀ x, ∃ σ w, Flag D σ ∧ (∀ t ∈ σ, t ∈ T.complex.faces) ∧ Carried w σ ∧
    (T.homeomorph x).val = mean σ w ∧ (U.homeomorph x).val = push (mark T) σ w

theorem subdivide [T2Space X] : ∃ U, Step T D U := by
  let A : Panels T D → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (A p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have he (p q : Panels T D) (z : A p) (w : A q) :
      point T D p z = point T D q w ↔
        push (mark T) p.val z.val = push (mark T) q.val w.val := by
    constructor
    · intro h
      have hx := unique p.property.1 q.property.1 z.property w.property
        (by rw [← point_value T D p z,← point_value T D q w,h])
      obtain ⟨σ,hs,hz⟩ := carrier_exists z.property
      have hw : Carried w.val σ := hx ▸ hz
      rw [← push_subset hs hz.1,← push_subset (hw.mono w.property) hw.1,hx]
    intro h
    have hx := push_inj T (legal T D p) (legal T D q) z.property w.property h
    apply T.homeomorph.injective
    apply Subtype.ext
    obtain ⟨σ,hs,hz⟩ := carrier_exists z.property
    have hw : Carried w.val σ := hx ▸ hz
    rw [point_value,point_value,← mean_subset hs hz.1.2.1,
      ← mean_subset (hw.mono w.property) hw.1.2.1,hx]
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := A) (fun p => p.val.image (mark T))
    (fun p z => push (mark T) p.val z.val)
    (fun p => (push_continuous _ _).comp continuous_subtypeVal)
    (fun p => push_range (good_mark T D p)) (point T D) (continuous_point T D)
    (locally_finite T D) (covers T D) he
  refine ⟨U,?_⟩
  intro x
  obtain ⟨p,z,rfl⟩ := covers T D x
  obtain ⟨σ,hs,hz⟩ := carrier_exists z.property
  exact ⟨σ,z.val,p.property.1.mono hs,fun _ h => legal T D p _ (hs h),hz,
    (point_value T D p z).trans (mean_subset hs hz.1.2.1).symm,
    (hu p z).trans (push_subset hs hz.1).symm⟩

end Adaptive
end ANNS.ChapterIII.Triangulations
