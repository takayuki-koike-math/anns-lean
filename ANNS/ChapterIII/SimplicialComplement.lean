module

public import ANNS.ChapterIII.OrthantAssembly
public import ANNS.ChapterIII.OrbitCriterion
public import ANNS.ChapterIII.FiniteProductCells

/-! # Triangulating complements of subcomplexes

Barycentric subdivision makes the deleted subcomplex induced.
The orthant construction then gives another locally finite triangulation
on the complement, preserving all the surviving traces of subcomplexes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open CWBridge ComplexGeometry.AnalyticGeometry ChapterII.FaceNeighborhood

variable {T : Triangulation X ι} {S : Set X} {s : Finset ι} {x y : X}
    {U : Triangulation X (Finset ι)}

theorem Nested.Subdivides.shared (h : Subdivides T U) (he : Shared U x y) : Shared T x y := by
  obtain ⟨σ,hx,hy⟩ := he
  obtain ⟨s,hs,hl⟩ := (h x σ hx).1.top hx.nonempty
  exact ⟨s,Motion.top_face h hx hs hl,Motion.top_face h hy hs hl⟩

variable [T2Space X]

theorem OnFaces.patch_subset (h : OnFaces T S) (hx : Carried (T.homeomorph x).val s)
    (hx' : x ∈ S) : patch T s ⊆ S := by
  let := complex T
  let i := index s (hx.mem (T.homeomorph x).property)
  change patch T i.2.val ⊆ S
  rw [← disk_eq T i]
  apply all_faces h.closed h.adapted
  rw [interior_eq T i]
  exact ⟨x,hx,hx'⟩

theorem Nested.Subdivides.part (h : Subdivides T U) (hs : OnFaces T S) :
    Sᶜ = Orthant.Part U {s | patch T s ⊆ S} := by
  ext x
  obtain ⟨σ,_,hx⟩ := exists_face (U.homeomorph x).property
  obtain ⟨t,ht,hl⟩ := (h x σ hx).1.top hx.nonempty
  have he := Motion.top_face h hx ht hl
  constructor
  · intro hn
    exact ⟨t,fun ha => hn (ha he.1),hx.2 t ht⟩
  rintro ⟨s,hs',hp⟩ hm
  have hm' := hs.patch_subset he hm
  have hh : s ∈ σ := by_contra fun hn => hp.ne' (hx.1.2.1 _ hn)
  exact hs' (fun _ hy => hm' (closedFace_mono (hl _ hh) hy))

theorem OnFaces.restrict (h : OnFaces T S) :
    ∃ V : Triangulation (↥(Sᶜ : Set X)) (Orthant.Label (Finset ι)),
      ∀ B, OnFaces T B → OnFaces V (Subtype.val ⁻¹' B) := by
  obtain ⟨U,hu⟩ := Nested.subdivision T
  let _ : LinearOrder (Finset ι) := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨V,hv⟩ := Orthant.assemble U {s | patch T s ⊆ S}
  let e := Homeomorph.setCongr (hu.part h)
  refine ⟨along e V,?_⟩
  intro B hb
  exact ⟨hb.closed.preimage continuous_subtypeVal,
    fun {x y} he => hb.shared (hu.shared (hv (x := e x) (y := e y) he))⟩

theorem OnFaces.complement (h : OnFaces T S) : Triangulable (↥(Sᶜ : Set X)) := by
  obtain ⟨V,_⟩ := h.restrict
  exact ⟨_,⟨V⟩⟩

theorem triangulable_complement (h : IsSubcomplex T S) : Triangulable (↥(Sᶜ : Set X)) :=
  (OnFaces.of_subcomplex h).complement

end ANNS.ChapterIII.Triangulations
