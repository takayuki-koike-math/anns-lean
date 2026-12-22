module

public import ANNS.ChapterIII.GraphWeights
public import ANNS.ChapterIII.FiniteFaceSheets
public import ANNS.ChapterIII.NestedPanels
public import ANNS.ChapterIII.PanelFiniteness

/-! # Barycentric panels lifted along a finite proper map

Each flag is lifted once for each sheet of its largest simplex. A vertex
records both its original face and the chosen lift of its barycenter.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace FiniteLift
open CWBridge

variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation Y ι} {p : X → Y}

open Nested GraphWeights

abbrev Panel (p : X → Y) (T : Triangulation Y ι) :=
  Σ r : Flags T, Sheets p T (Nested.last T r)

variable (a : Panel p T)

abbrev Domain (a : Panel p T) := ↥(closedFace a.1.val)
def liftPoint (a : Panel p T) (w : Domain a) : X := a.2.val (point T a.1 w)

def tag (a : Panel p T) (s : Finset ι) : X :=
  a.2.val (center T (if hs : s ∈ T.complex.faces then ⟨s,hs⟩ else Nested.last T a.1))

theorem tag_eq {s : Finset ι} (hs : s ∈ T.complex.faces) :
    tag a s = a.2.val (center T ⟨s,hs⟩) := by simp only [tag,dite_eq_left hs]

theorem base_mem (w : Domain a) :
    point T a.1 w ∈ patch T (Nested.last T a.1).val := by
  change (T.homeomorph _).val ∈ closedFace _
  rw [point_value]
  exact mean_face a.1.property.2.1 w.property (subset_last T a.1)

theorem project (w : Domain a) : p (liftPoint a w) = point T a.1 w :=
  a.2.property.1.2 _ (base_mem a w)

theorem continuous_lift : Continuous (liftPoint a) :=
  a.2.property.1.1.comp_continuous (continuous_point T a.1) (fun w => base_mem a w)

theorem section_sub {s : Finset ι} (hs : s ∈ a.1.val) :
    SectionOn p (patch T s) a.2.val :=
  a.2.property.1.mono fun _ hy => closedFace_mono (subset_last T a.1 _ hs) hy

theorem carrier_top {σ : Finset (Finset ι)} {w : Domain a}
    (hw : Carried w.val σ) {s : Finset ι} (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) :
    point T a.1 w ∈ stratum T s := by
  change Carried (T.homeomorph _).val _
  rw [point_value,← mean_subset (hw.mono w.property) hw.1.2.1]
  exact mean_carried (a.1.property.2.1.mono (hw.mono w.property)) hw hs hl

variable [T2Space X] [T2Space Y]

theorem lift_locally_finite (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) : LocallyFinite (fun a : Panel p T => range (liftPoint a)) := by
  let : ∀ r : Flags T, Finite (Sheets p T (Nested.last T r)) :=
    fun _ => finite_sheets h hf _
  apply PanelGluing.finite_over ((Nested.locally_finite T).preimage_continuous hp.continuous)
  rintro b _ ⟨z,rfl⟩
  exact ⟨z,(project b z).symm⟩

theorem lift_cover (hp : IsProperMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (h : OverFaces p T) (x : X) : ∃ a : Panel p T, ∃ w, liftPoint a w = x := by
  obtain ⟨s,hs,hx⟩ := exists_face (T.homeomorph (p x)).property
  obtain ⟨σ,w,hc,hl,hw,he⟩ := exists_mean hx
  let r : Flags T := ⟨σ,hw.nonempty,hc,fun u hu =>
    (T.complex.isRelLowerSet_faces hs).2 (hl u hu) (hc.ne _ hu)⟩
  let z : closedFace r.val := ⟨w,hw.1⟩
  have e : point T r z = p x := by
    apply T.homeomorph.injective
    apply Subtype.ext
    rw [point_value]
    exact he
  have hm : p x ∈ stratum T (Nested.last T r).val := by
    rw [← e]
    change Carried (T.homeomorph _).val _
    rw [point_value]
    exact mean_carried r.property.2.1 hw
      (r.property.2.1.top r.property.1).choose_spec.1 (subset_last T r)
  obtain ⟨g,hg⟩ := through hp hf h (Nested.last T r) hm
  refine ⟨⟨r,g⟩,z,?_⟩
  change g.val (point T r z) = x
  rw [e,hg]

variable {a} {b : Panel p T} {w : Domain a} {z : Domain b}
    {σ : Finset (Finset ι)} {s : Finset ι}

omit [T2Space X] [T2Space Y] in
theorem point_eq (he : w.val = z.val) : point T a.1 w = point T b.1 z := by
  obtain ⟨τ,_,hw⟩ := carrier_exists w.property
  have hz : Carried z.val τ := he ▸ hw
  apply T.homeomorph.injective
  apply Subtype.ext
  rw [point_value,point_value,← mean_subset (hw.mono w.property) hw.1.2.1,
    ← mean_subset (hz.mono z.property) hz.1.2.1,he]

theorem agree (h : OverFaces p T) (ha : s ∈ a.1.val) (hb : s ∈ b.1.val)
    (he : tag a s = tag b s) : EqOn a.2.val b.2.val (patch T s) := by
  have hs := a.1.property.2.2 s ha
  rw [tag_eq a hs,tag_eq b hs] at he
  exact unique_on_face h hs (section_sub a ha) (section_sub b hb) (center_mem ⟨s,hs⟩) he

theorem align (h : OverFaces p T) (hw : Carried w.val σ) (hz : Carried z.val σ)
    (hs : s ∈ σ) (hl : ∀ t ∈ σ, t ⊆ s) (he : tag a s = tag b s) :
    liftPoint b z = a.2.val (point T b.1 z) :=
  (agree h (hw.mono w.property hs) (hz.mono z.property hs) he
    (carrier_top b hz hs hl).1).symm

theorem push_lift (h : OverFaces p T) (he : liftPoint a w = liftPoint b z) :
    push (tag a) w.val = push (tag b) z.val := by
  have ep := (project a w).symm.trans ((congrArg p he).trans (project b z))
  have ew : w.val = z.val := by
    apply Nested.unique a.1.property.2.1 b.1.property.2.1 w.property z.property
    rw [← point_value T a.1 w,← point_value T b.1 z,ep]
  obtain ⟨τ,_,hw⟩ := carrier_exists w.property
  have hz : Carried z.val τ := ew ▸ hw
  obtain ⟨u,hu,hl⟩ := (a.1.property.2.1.mono (hw.mono w.property)).top hw.nonempty
  have hsu := a.1.property.2.2 _ (hw.mono w.property hu)
  have eq : a.2.val (point T a.1 w) = b.2.val (point T a.1 w) :=
    he.trans (congrArg b.2.val ep.symm)
  have hsub := unique_on_face h hsu (section_sub a (hw.mono w.property hu))
    (section_sub b (hz.mono z.property hu)) (carrier_top a hw hu hl) eq
  rw [← ew]
  apply push_eq hw
  intro t ht
  have hst := a.1.property.2.2 _ (hw.mono w.property ht)
  rw [tag_eq a hst,tag_eq b hst]
  exact hsub (closedFace_mono (hl _ ht) (center_mem (T := T) ⟨t,hst⟩).1)

theorem pull_lift (h : OverFaces p T) (he : push (tag a) w.val = push (tag b) z.val) :
    liftPoint a w = liftPoint b z := by
  obtain ⟨τ,_,hw⟩ := carrier_exists w.property
  obtain ⟨ρ,_,hz⟩ := carrier_exists z.property
  obtain ⟨ew,ht⟩ := GraphWeights.recover hw hz he
  have hz' : Carried z.val τ := ew ▸ hw
  obtain ⟨u,hu,hl⟩ := (a.1.property.2.1.mono (hw.mono w.property)).top hw.nonempty
  exact (congrArg a.2.val (point_eq (a := a) (b := b) (w := w) (z := z) ew)).trans
    (align h hw hz' hu hl (ht u hu)).symm

end FiniteLift
end ANNS.ChapterIII.Triangulations
