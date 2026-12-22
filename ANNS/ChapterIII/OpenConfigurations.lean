module

public import ANNS.ChapterIII.SimplicialQuotient
public import ANNS.ChapterIII.SimplicialOpen
public import ANNS.ChapterIII.CurveConfigurations

/-! # Configurations on unrestricted invariant open domains -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


variable {J L : Type} {F : L → Set X} {G : Subgroup (Equiv.Perm J)}
    {Y : Type} [TopologicalSpace Y] {q : (J → X) → Y}
    [Finite J] [T2Space X] [WeaklyLocallyCompactSpace X] [T2Space Y]

theorem PowerOrbit.samples (h : PowerOrbit G q) {T : Triangulation X ι}
    (hf : ∀ l, OnFaces T (F l)) :
    ∃ κ : Type, ∃ W : Triangulation Y κ,
      ∀ x y, Shared W (q x) (q y) → ∃ u, q x = q u ∧
        (∀ i j, u i = u j ↔ y i = y j) ∧ (∀ i l, u i ∈ F l ↔ y i ∈ F l) := by
  rcases isEmpty_or_nonempty J with hJ|hJ
  · have : Subsingleton Y := h.quotient.surjective.subsingleton
    obtain ⟨κ,⟨W⟩⟩ := singleton_space Y
    exact ⟨κ,W,fun x y _ => ⟨x,rfl,fun i => isEmptyElim i,fun i => isEmptyElim i⟩⟩
  let := h.weak_local
  let := Fintype.ofFinite J
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨U,hu⟩ := Prism.triangulation (ι := fun _ : J => ι)
    (X := fun _ => X) (fun _ => T)
  obtain ⟨W,hw⟩ := (hu.acts h.orbit).lift_shared h.proper h.quotient.surjective
  refine ⟨_,W,?_⟩
  intro x y he
  obtain ⟨u,hu',hs⟩ := hw x y he
  refine ⟨u,hu',?_,?_⟩
  · obtain ⟨s,hx,hy⟩ := hs
    exact fun i j => (hu.diagonal hx i j).trans (hu.diagonal hy i j).symm
  intro i l
  have h' := hu.projected_shared hs i
  exact ⟨(hf _).shared h',(hf _).shared h'.symm⟩

end ANNS.ChapterIII.Triangulations

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

open TopologicalSpace ANNS.ChapterIII.SteinCover.Basis.Configuration
open Dimension ANNS.ChapterII.Ringed Triangulations

variable {J L : Type} [Finite J] {X : Type} [TopologicalSpace X] {G : Subgroup (Equiv.Perm J)}

theorem Symmetric.any_open_cells [T2Space X] [WeaklyLocallyCompactSpace X]
    {ι : Type} {T : Triangulation X ι} {F : L → Set X} {V : Opens (J → X)}
    (hf : ∀ l, OnFaces T (F l)) (a : Stable G V) :
    ∃ κ : Type, ∃ U : Triangulation (Orbit G V) κ,
      ∀ B, RelativeTests F V (forget G ⁻¹' B) → OnFaces U B := by
  let := hausdorff G X
  have hq := quotient G X
  obtain ⟨_,W,hw⟩ := hq.samples hf
  have ho : IsOpen (excluded G V)ᶜ :=
    (hq.proper.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl
  obtain ⟨_,U,hu⟩ := Triangulations.open_cells W ho
  obtain ⟨e,he⟩ := restriction a
  refine ⟨_,along e U,?_⟩
  intro B hb
  refine ⟨(topology G V).isCoinducing.isClosed_preimage.mp hb.closed,?_⟩
  intro x y hs hx
  obtain ⟨x,rfl⟩ := (topology G V).surjective x
  obtain ⟨y,rfl⟩ := (topology G V).surjective y
  have hh := hu (x := e (forget G x)) (y := e (forget G y)) hs
  rw [he,he] at hh
  obtain ⟨u,heq,hd,hf'⟩ := hw _ _ hh
  obtain ⟨π,hπ,rfl⟩ := (hq.orbit _ _).mp heq
  let z : V := ⟨_,a π hπ x.val x.property⟩
  have hz : forget G x = forget G z := (a.relabel.orbit _ _).mpr ⟨π,hπ,rfl⟩
  exact hb.tests (x := z) (y := y) hd hf' (show forget G z ∈ B from hz ▸ hx)

variable {R : LocRingSpC} {F : L → Set R.space} {V : Opens (J → R.space)}

theorem open_configuration_cells (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    (D : Space R V G) (a : Stable G V) :
    ∃ κ : Type, ∃ U : Triangulation D.obj.space κ,
      ∀ B, RelativeTests F V (D.point ⁻¹' B) → OnFaces U B := by
  let := h.hausdorff
  let := remark_2_30 h
  obtain ⟨_,T,_,ht,_⟩ := complex_curve_subordinate h hd hf hl
    (V := fun _ => univ) (fun _ => Filter.univ_mem)
  obtain ⟨_,U,hu⟩ := Symmetric.any_open_cells (T := T.triangulation)
    (fun l => OnFaces.of_subcomplex (ht l)) a
  let e := D.model.identify
  refine ⟨_,along e U,?_⟩
  intro B hb
  have he : forget G ⁻¹' (e '' B) = D.point ⁻¹' B := by
    ext x
    rw [mem_preimage,← D.identify x]
    exact e.injective.mem_set_image
  simpa only [e.injective.preimage_image] using (hu (e '' B) (he.symm ▸ hb)).preimage e

theorem theorem_2_55_open_configuration {m : ℕ}
    (h : IsComplexSpace R) (hd : ∀ x, localDim R x ≤ 1)
    (hf : ∀ l, AnalyticSubset R (F l)) (hl : LocallyFinite F)
    (D : Space R V G) (a : Stable G V)
    {S : Set D.obj.space} (hs : AnalyticSubset D.obj S)
    {B : Fin m → Set (vanishing D.obj S).base}
    (ha : RelativeTests F V (D.point ⁻¹' S))
    (hb : ∀ j, RelativeTests F V (D.point ⁻¹' ((vanishing D.obj S).j '' B j))) :
    Triangulates S (fun j => (vanishing D.obj S).j '' B j) := by
  let := D.model.complex.hausdorff
  obtain ⟨_,U,hu⟩ := open_configuration_cells h hd hf hl D a
  refine (hu S ha).triangulates (fun j => hu _ (hb j)) ?_
  rintro j _ ⟨y,_,rfl⟩
  exact (support_vanishing hs).le y.property

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
