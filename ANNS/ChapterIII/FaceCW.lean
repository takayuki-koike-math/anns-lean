module

public import ANNS.ChapterIII.FaceCell

/-! # A locally finite realization carries a CW structure

We use exactly the nonempty faces as cells. No uniform bound on dimension
or global finiteness is required.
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

namespace CWBridge

open Metric FaceDisk

variable {n : ℕ}

abbrev Faces (K : PreAbstractSimplicialComplex ι) := Σ n, SFace K n

def index (s : Finset ι) (hs : s ∈ K.faces) : Faces K :=
  ⟨s.card - 1,s,hs,by have := Finset.card_pos.mpr (K.isRelLowerSet_faces hs).1; omega⟩

def face : Faces K ↪ K.faces where
  toFun i := ⟨i.2.val,i.2.property.1⟩
  inj' := by
    rintro ⟨n,i⟩ ⟨m,j⟩ h
    have e : i.val = j.val := congrArg Subtype.val h
    have : n = m := Nat.succ.inj (i.property.2.symm.trans ((congrArg Finset.card e).trans j.property.2))
    subst m
    exact congrArg (Sigma.mk n) (Subtype.ext e)

theorem locally_finite (T : Triangulation X ι) :
    LocallyFinite (fun i : Faces T.complex => patch T i.2.val) :=
  (T.locallyFinite.preimage_continuous T.homeomorph.continuous).comp_injective face.injective

theorem disjoint_strata (T : Triangulation X ι) :
    (univ : Set (Faces T.complex)).PairwiseDisjoint
      (fun i => (cm T i.2).equiv '' ball 0 1) := by
  intro i _ j _ h
  change Disjoint ((cm T i.2).equiv '' ball 0 1) ((cm T j.2).equiv '' ball 0 1)
  rw [cm_open,cm_open]
  refine disjoint_left.mpr ?_
  intro x hx hy
  exact h (face.injective (Subtype.ext (Carried.unique hx hy)))

theorem boundary (T : Triangulation X ι) (s : SFace T.complex n) :
    ∃ I : ∀ m, Finset (SFace T.complex m), MapsTo (cm T s).equiv (sphere 0 1)
      (⋃ (m < n) (j ∈ I m), (cm T j).equiv '' disk m) := by
  have hf (m : ℕ) : {t : SFace T.complex m | t.val ⊆ s.val}.Finite := by
    exact ((s.val.powerset.finite_toSet).preimage Subtype.val_injective.injOn).subset
      fun _ ht => Finset.mem_powerset.mpr ht
  refine ⟨fun m => (hf m).toFinset,?_⟩
  intro v hv
  have hv' : (cm T s).equiv v ∈ patch T s.val := by
    rw [← (cm T s).image]
    exact mem_image_of_mem _ (sphere_subset_closedBall hv)
  obtain ⟨t,hsub,ht⟩ := carrier_exists hv'
  have hne : t ≠ s.val := fun h => (cm T s).rim v hv (h ▸ ht)
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
  have ht' : t ∈ T.complex.faces := (T.complex.isRelLowerSet_faces s.property.1).2 hsub ht.nonempty
  let i := index t ht'
  have hlt' : i.1 < n := by
    change t.card - 1 < n
    have := s.property.2
    have := Finset.card_pos.mpr ht.nonempty
    omega
  have hi : i.2 ∈ (hf i.1).toFinset := (hf _).mem_toFinset.mpr hsub
  refine mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨hlt',mem_iUnion.mpr ⟨i.2,mem_iUnion.mpr ⟨hi,?_⟩⟩⟩⟩
  rw [(cm T _).image]
  exact ht.1

theorem exists_index (T : Triangulation X ι) (x : X) :
    ∃ i : Faces T.complex, x ∈ patch T i.2.val := by
  obtain ⟨s,hs,hx⟩ := (T.homeomorph x).property
  exact ⟨index s hs,hx⟩

@[instance_reducible] def complex (T : Triangulation X ι) : CWComplex (univ : Set X) where
  cell := SFace T.complex
  map _ s := (cm T s).equiv
  source_eq _ s := (cm T s).source
  continuousOn _ s := (cm T s).continuous
  continuousOn_symm _ s := (cm T s).inverse
  pairwiseDisjoint' := disjoint_strata T
  mapsTo' _ s := boundary T s
  closed' A _ h := by
    have he : A = ⋃ i : Faces T.complex, A ∩ patch T i.2.val := by
      ext x
      exact ⟨fun hx => by obtain ⟨i,hi⟩ := exists_index T x; exact mem_iUnion.mpr ⟨i,hx,hi⟩,
        fun hx => (mem_iUnion.mp hx).elim fun _ hi => hi.1⟩
    rw [he]
    refine ((locally_finite T).subset fun _ => inter_subset_right).isClosed_iUnion ?_
    intro i
    rw [← (cm T i.2).image]
    exact h _ _
  union' := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,hi⟩ := exists_index T x
    rw [← (cm T i.2).image] at hi
    exact mem_iUnion.mpr ⟨i.1,mem_iUnion.mpr ⟨i.2,hi⟩⟩

end CWBridge
end ANNS.ChapterIII.Triangulations
