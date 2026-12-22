module

public import ANNS.ChapterIII.NestedUniqueness
public import ANNS.ChapterIII.NestedExistence
public import ANNS.ChapterIII.SharedSimplices
public import ANNS.ChapterIII.LocallyFinitePanels

/-! # Barycentric subdivision of a locally finite triangulation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


namespace Nested

variable {σ τ : Finset (Finset ι)} {s t : Finset ι}
    {w z : Finset ι → ℝ} {c : ℝ}


open CWBridge

variable (T : Triangulation X ι)

def Flags : Set (Finset (Finset ι)) :=
  {σ | σ.Nonempty ∧ Chain σ ∧ ∀ t ∈ σ, t ∈ T.complex.faces}

def last (p : Flags T) : T.complex.faces :=
  ⟨_,p.property.2.2 _ (p.property.2.1.top p.property.1).choose_spec.1⟩

theorem subset_last (p : Flags T) : ∀ s ∈ p.val, s ⊆ (last T p).val :=
  (p.property.2.1.top p.property.1).choose_spec.2

def point (p : Flags T) (x : closedFace p.val) : X :=
  (T.homeomorph.symm ⟨_,_,(last T p).property,mean_face p.property.2.1 x.property (subset_last T p)⟩)

theorem point_value (p : Flags T) (x : closedFace p.val) :
    (T.homeomorph (point T p x)).val = mean p.val x.val := by
  unfold point
  rw [Homeomorph.apply_symm_apply]

theorem continuous_point (p : Flags T) : Continuous (point T p) :=
  T.homeomorph.symm.continuous.comp (((mean_continuous p.val).comp continuous_subtypeVal).subtype_mk _)

theorem covers (x : X) : ∃ p z, point T p z = x := by
  obtain ⟨s,hs,hx⟩ := exists_face (T.homeomorph x).property
  obtain ⟨σ,w,hc,hl,hw,he⟩ := exists_mean hx
  have hσ : σ ∈ Flags T :=
    ⟨hw.nonempty,hc,fun u hu => (T.complex.isRelLowerSet_faces hs).2 (hl u hu) (hc.ne _ hu)⟩
  refine ⟨⟨σ,hσ⟩,⟨w,hw.1⟩,T.homeomorph.injective (Subtype.ext ?_)⟩
  rw [point_value]
  exact he

theorem locally_finite : LocallyFinite (fun p => range (point T p)) := by
  intro x
  obtain ⟨V,hv,hf⟩ := (T.locallyFinite.preimage_continuous T.homeomorph.continuous) x
  have h := hf.biUnion (t := fun s => (s.val.powerset.powerset : Set (Finset (Finset ι))))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨V,hv,(h.preimage (f := fun p : Flags T => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨z,rfl⟩,hz⟩
  have hm : point T p z ∈ patch T (last T p).val := by
    change (T.homeomorph (point T p z)).val ∈ closedFace (last T p).val
    rw [point_value]
    exact mean_face p.property.2.1 z.property (subset_last T p)
  exact mem_iUnion₂.mpr ⟨last T p,⟨_,hm,hz⟩,
    Finset.mem_powerset.mpr (fun _ ht => Finset.mem_powerset.mpr (subset_last T p _ ht))⟩

def Subdivides (U : Triangulation X (Finset ι)) : Prop :=
  ∀ x σ, Carried (U.homeomorph x).val σ → Chain σ ∧
    mean σ (U.homeomorph x).val = (T.homeomorph x).val

theorem subdivision [T2Space X] : ∃ U : Triangulation X (Finset ι), Subdivides T U := by
  let D : Flags T → Type := fun p => ↥(closedFace p.val)
  let _ : ∀ p, CompactSpace (D p) :=
    fun p => isCompact_iff_compactSpace.mp (Riemann.isCompact_closedFace p.val)
  have he (p q : Flags T) (z : D p) (w : D q) : point T p z = point T q w ↔ z.val = w.val := by
    constructor
    · intro h
      apply unique p.property.2.1 q.property.2.1 z.property w.property
      rw [← point_value T p z,← point_value T q w,h]
    intro h
    apply T.homeomorph.injective
    apply Subtype.ext
    obtain ⟨σ,hs,hz⟩ := carrier_exists z.property
    have hw : Carried w.val σ := h ▸ hz
    rw [point_value,point_value,← mean_subset hs hz.1.2.1,
      ← mean_subset (hw.mono w.property) hw.1.2.1,h]
  obtain ⟨U,_,hu⟩ := PanelGluing.assemble (D := D) (fun p => p.val)
    (fun _ => Subtype.val) (fun _ => continuous_subtypeVal) (fun _ => Subtype.range_coe)
    (point T) (continuous_point T) (locally_finite T) (covers T) he
  refine ⟨U,?_⟩
  intro x σ hx
  obtain ⟨p,z,rfl⟩ := covers T x
  rw [hu] at hx ⊢
  exact ⟨p.property.2.1.mono (hx.mono z.property),
    (mean_subset (hx.mono z.property) hx.1.2.1).trans (point_value T p z).symm⟩

end Nested
end ANNS.ChapterIII.Triangulations
