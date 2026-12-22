module

public import ANNS.ChapterIII.ResolutionOpenCrossings

/-! # ANNS III.2.72. A bounded connected part of a regular locus meeting all branches -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 246000
set_option maxRecDepth 6500

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary

open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Components IdentityGluing Crossings
attribute [local instance] OpenLift.incl_open
variable {R T S : LocRingSpC}

/-- Two points of a connected regular locus lie in a connected subset whose
closure in the ambient space is compact. -/
theorem regular_link (h : IsComplexSpace R) (hc : IsConnected (regularSet R))
    {p q : R.space} (hp : p ∈ regularSet R) (hq : q ∈ regularSet R) :
    ∃ C : Set R.space, IsConnected C ∧ C ⊆ regularSet R ∧
      p ∈ C ∧ q ∈ C ∧ IsCompact (closure C) := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  let A : Set R.space := {y | ∃ C : Set R.space, IsConnected C ∧ C ⊆ regularSet R ∧
      p ∈ C ∧ y ∈ C ∧ IsCompact (closure C)}
  have local_link (x : R.space) (hx : x ∈ regularSet R) :
      ∃ V : Set R.space, IsOpen V ∧ x ∈ V ∧ V ⊆ regularSet R ∧
        ∀ z ∈ V, z ∈ A → V ⊆ A := by
    obtain ⟨K,hk,hxk,hkr⟩ := exists_compact_subset (regularSet_open R) hx
    obtain ⟨U,hxu,hu,huconn,_⟩ := regular_neighbourhoods h (all_analytic R)
      (irreducible_at h hx) (mem_interior_iff_mem_nhds.mp hxk)
    rw [← whole_part h] at huconn
    have e : regularSet R ∩ (U : Set R.space) = (U : Set R.space) :=
      inter_eq_right.mpr (hu.trans hkr)
    rw [e] at huconn
    refine ⟨U,U.isOpen,hxu,hu.trans hkr,?_⟩
    rintro z hz ⟨C,cc,cr,hpc,hzc,kc⟩ y hy
    refine ⟨C ∪ U,IsConnected.union ⟨z,hzc,hz⟩ cc huconn,
      union_subset cr (hu.trans hkr),Or.inl hpc,Or.inr hy,?_⟩
    rw [closure_union]
    exact kc.union (hk.closure_of_subset hu)
  have oa : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hr : x ∈ regularSet R := by
      obtain ⟨C,_,cr,_,he,_⟩ := hx
      exact cr he
    obtain ⟨V,ho,hv,_,hs⟩ := local_link x hr
    exact mem_of_superset (ho.mem_nhds hv) (hs x hv hx)
  have ob : IsOpen (regularSet R \ A) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨V,ho,hv,hr,hs⟩ := local_link x hx.1
    exact mem_of_superset (ho.mem_nhds hv) fun y hy =>
      ⟨hr hy,fun ha => hx.2 (hs y hy ha hv)⟩
  have ha : p ∈ A :=
    ⟨{p},isConnected_singleton,singleton_subset_iff.mpr hp,rfl,rfl,
      isCompact_singleton.closure⟩
  change q ∈ A
  by_contra hn
  have cov : regularSet R ⊆ A ∪ (regularSet R \ A) :=
    fun x hx => or_iff_not_imp_left.mpr fun nx => ⟨hx,nx⟩
  obtain ⟨_,_,hw,hw'⟩ := hc.isPreconnected _ _ oa ob cov ⟨p,hp,ha⟩ ⟨q,hq,hq,hn⟩
  exact hw'.2 hw

/-- In an irreducible space one relatively compact connected subset of the
regular locus has closure containing a neighborhood of the prescribed point.
Each of the finitely many local branches is linked to a common regular point. -/
theorem compact_regular_core (h : IsComplexSpace R) (hi : Branches.GloballyIrreducible R)
    (x : R.space) :
    ∃ E : Set R.space, E ⊆ regularSet R ∧ IsConnected E ∧
      IsCompact (closure E) ∧ closure E ∈ 𝓝 x := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  have hc := (Dimension.irreducible_iff_connected h).mp hi
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨K,hk,hx,_⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  let s := Branches.components h (Branches.analytic_top h x)
  have make (q : s) : ∃ C : Set R.space, IsConnected C ∧ C ⊆ regularSet R ∧
      p ∈ C ∧ IsCompact (closure C) ∧ q.val ≤ setGerm R x (closure C) := by
    obtain ⟨C,cc,ck,cr,_,_,ce⟩ := branch_piece h
      ((Branches.mem_components h (Branches.analytic_top h x)).mp q.property)
      (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨y,hy⟩ := cc.nonempty
    obtain ⟨D,dc,dr,hpd,hyd,kd⟩ := regular_link h hc hp (cr hy)
    refine ⟨C ∪ D,IsConnected.union ⟨y,hy,hyd⟩ cc dc,union_subset cr dr,Or.inr hpd,?_,?_⟩
    · rw [closure_union]
      exact (hk.closure_of_subset ck).union kd
    rw [← ce]
    exact Branches.set_le.mpr (Eventually.of_forall fun _ => fun hz =>
      closure_mono (show C ⊆ C ∪ D from subset_union_left) hz)
  choose C cc cr cp kc ce using make
  let L := insert p (⋃ q : s, closure (C q))
  have kl : IsCompact L := (isCompact_iUnion kc).insert p
  have hp' : p ∈ regularSet R ∩ L := ⟨hp,mem_insert _ _⟩
  let E := connectedComponentIn (regularSet R ∩ L) p
  have he : E ⊆ regularSet R ∩ L := connectedComponentIn_subset _ _
  refine ⟨E,he.trans inter_subset_left,isConnected_connectedComponentIn_iff.mpr hp',
    kl.closure_of_subset (he.trans inter_subset_right),?_⟩
  have top : (⊤ : SetGerm R x) ≤ setGerm R x (closure E) := by
    conv_lhs => rw [← Branches.decompose h (Branches.analytic_top h x)]
    apply Finset.sup_le
    intro Q hq
    let q : s := ⟨Q,hq⟩
    have sub : C q ⊆ E := (cc q).isPreconnected.subset_connectedComponentIn (cp q)
      fun _ hz => ⟨cr q hz,Or.inr (mem_iUnion.mpr ⟨q,subset_closure hz⟩)⟩
    exact (ce q).trans (Branches.set_le.mpr (Eventually.of_forall fun _ =>
      fun hz => closure_mono sub hz))
  exact ((Branches.set_le (A := Set.univ)).mp top).mono fun _ hz => hz trivial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
