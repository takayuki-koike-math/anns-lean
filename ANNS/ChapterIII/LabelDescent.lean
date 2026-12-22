module

public import ANNS.ChapterIII.LabelProjection

/-! # Descent by relabeling along a proper surjection -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Descent

open CWBridge
variable {κ : Type} {s t : Finset ι} {x y : ι → ℝ} {f : ι → κ}


variable {Y : Type} [TopologicalSpace Y] {q : X → Y}
    {T : Triangulation X ι} {U : Triangulation Y κ}

structure Criterion (T : Triangulation X ι) (q : X → Y) (f : ι → κ) : Prop where
  inj : ∀ s ∈ T.complex.faces, InjOn f s
  fibers : ∀ x y s t, Carried (T.homeomorph x).val s → Carried (T.homeomorph y).val t →
    (q x = q y ↔ push f s (T.homeomorph x).val = push f t (T.homeomorph y).val)

omit [TopologicalSpace Y] in
theorem Criterion.closed_fibers (h : Criterion T q f) (x y : X) (s t : Finset ι)
    (hx : (T.homeomorph x).val ∈ closedFace s) (hy : (T.homeomorph y).val ∈ closedFace t) :
    q x = q y ↔ push f s (T.homeomorph x).val = push f t (T.homeomorph y).val := by
  obtain ⟨a,ha,hx⟩ := carrier_exists hx
  obtain ⟨b,hb,hy⟩ := carrier_exists hy
  rw [← push_subset ha hx.1,← push_subset hb hy.1]
  exact h.fibers _ _ _ _ hx hy

def Records (T : Triangulation X ι) (q : X → Y) (f : ι → κ)
    (U : Triangulation Y κ) : Prop :=
  ∀ x s, Carried (T.homeomorph x).val s →
    (U.homeomorph (q x)).val = push f s (T.homeomorph x).val

theorem Criterion.carried (h : Criterion T q f) (hr : Records T q f U)
    {x : X} (hx : Carried (T.homeomorph x).val s) :
    Carried (U.homeomorph (q x)).val (s.image f) := by
  rw [hr _ _ hx]
  exact push_carried (h.inj _ (hx.mem (T.homeomorph x).property)) hx

theorem Criterion.descend [T2Space Y] [WeaklyLocallyCompactSpace Y]
    (h : Criterion T q f) (hp : IsProperMap q) (ho : Surjective q) :
    ∃ U : Triangulation Y κ, Records T q f U := by
  let D : T.complex.faces → Type := fun s => ↥(closedFace s.val)
  let _ : ∀ s, CompactSpace (D s) :=
    fun s => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace s.val)
  let x := fun (s : T.complex.faces) (v : D s) => ((coords T s.property).symm v).val
  have hx (s : T.complex.faces) (v : D s) : (T.homeomorph (x s v)).val = v.val :=
    congrArg Subtype.val ((coords T s.property).apply_symm_apply v)
  let g := fun (s : T.complex.faces) (v : D s) => q (x s v)
  have hc (s : T.complex.faces) : Continuous (g s) :=
    hp.continuous.comp (continuous_subtypeVal.comp (coords T s.property).symm.continuous)
  have hl : LocallyFinite (fun s => range (g s)) := by
    refine (PanelGluing.proper_image (T.locallyFinite.preimage_continuous
      T.homeomorph.continuous) hp).subset ?_
    rintro s _ ⟨v,rfl⟩
    exact ⟨x s v,((coords T s.property).symm v).property,rfl⟩
  have he (s t : T.complex.faces) (v : D s) (w : D t) :
      g s v = g t w ↔ push f s.val v.val = push f t.val w.val := by
    rw [← hx s v,← hx t w]
    exact h.closed_fibers _ _ _ _ ((coords T s.property).symm v).property
      ((coords T t.property).symm w).property
  have cov (y : Y) : ∃ s v, g s v = y := by
    obtain ⟨z,rfl⟩ := ho y
    obtain ⟨s,hs,hz⟩ := (T.homeomorph z).property
    exact ⟨⟨s,hs⟩,coords T hs ⟨z,hz⟩,congrArg (fun p => q p.val)
      ((coords T hs).symm_apply_apply ⟨z,hz⟩)⟩
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := D) (fun s => s.val.image f)
    (fun s v => push f s.val v.val) (fun _ => (push_continuous _ _).comp continuous_subtypeVal)
    (fun s => push_range (h.inj _ s.property)) g hc hl cov he
  refine ⟨U,?_⟩
  intro z s hz
  have hs := hz.mem (T.homeomorph z).property
  let v := coords T hs ⟨z,hz.1⟩
  have hq : g ⟨s,hs⟩ v = q z :=
    congrArg (fun p => q p.val) ((coords T hs).symm_apply_apply ⟨z,hz.1⟩)
  exact (congrArg (fun y => (U.homeomorph y).val) hq.symm).trans (hu ⟨s,hs⟩ v)

end Descent
end ANNS.ChapterIII.Triangulations
