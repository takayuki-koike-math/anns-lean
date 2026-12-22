module

public import ANNS.ChapterIII.FaceCarrier

/-! # Locally finite gluing of closed simplices

We allow infinitely many compact panels. Their disjoint union remains a
quotient presentation of both spaces because the panels form locally
finite families of closed sets on both sides. Local finiteness on just
one side suffices. A positive vertex coordinate gives a neighborhood
on the realization side meeting only panels incident to that vertex.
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

namespace PanelGluing

open ANNS.Riemann
variable {P : Type} {D : P → Type} [∀ p, TopologicalSpace (D p)] 
    [∀ p, CompactSpace (D p)] {s : P → Finset ι} {Y : Type} [TopologicalSpace Y]


theorem closed_sum [T2Space X] {f : ∀ p, D p → X} (hf : ∀ p, Continuous (f p))
    (hl : LocallyFinite (fun p => range (f p))) :
    IsClosedMap (fun a : Sigma D => f a.1 a.2) := by
  intro A hA
  have he : (fun a : Sigma D => f a.1 a.2) '' A = ⋃ p, f p '' (Sigma.mk p ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨⟨p,z⟩,hz,rfl⟩
      exact mem_iUnion.mpr ⟨p,z,hz,rfl⟩
    intro hx
    obtain ⟨p,z,hz,rfl⟩ := mem_iUnion.mp hx
    exact ⟨⟨p,z⟩,hz,rfl⟩
  rw [he]
  exact (hl.subset (fun _ => image_subset_range _ _)).isClosed_iUnion fun p =>
    ((isClosed_sigma_iff.mp hA p).isCompact.image (hf p)).isClosed

theorem star_mem {y : realization (panelComplex s)} {i : ι} {t : Finset ι}
    (hy : y ∈ star (panelComplex s) {i}) (ht : y.val ∈ closedFace t) : i ∈ t := by
  by_contra hn
  exact (hy i (Finset.mem_singleton_self _)).ne' (ht.2.1 i hn)

theorem near {x : realization (panelComplex s)} :
    ∃ i, star (panelComplex s) {i} ∈ 𝓝 x := by
  obtain ⟨t,_,ht⟩ := exists_face x.property
  obtain ⟨i,hi⟩ := ht.nonempty
  exact ⟨i,(isOpen_star _ _).mem_nhds (fun _ h => Finset.mem_singleton.mp h ▸ ht.2 _ hi)⟩

theorem locally_finite_faces (hv : ∀ i, {p | i ∈ s p}.Finite) :
    LocallyFinite (closedFaceIn (panelComplex s)) := by
  intro x
  obtain ⟨i,hi⟩ := near (x := x)
  have h := (hv i).biUnion (t := fun p => ((s p).powerset : Set (Finset ι)))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨_,hi,(h.preimage (f := fun z : (panelComplex s).faces => z.val)
    Subtype.val_injective.injOn).subset ?_⟩
  rintro t ⟨y,hy,hy'⟩
  obtain ⟨p,hp⟩ := t.property.2
  exact mem_iUnion₂.mpr ⟨p,hp (star_mem hy' hy),Finset.mem_powerset.mpr hp⟩

variable [T2Space X]

theorem assemble (s : P → Finset ι)
    (c : ∀ p, D p → ι → ℝ) (hc : ∀ p, Continuous (c p))
    (hr : ∀ p, range (c p) = closedFace (s p))
    (f : ∀ p, D p → X) (hf : ∀ p, Continuous (f p))
    (hl : LocallyFinite (fun p => range (f p)))
    (hcover : ∀ x, ∃ p a, f p a = x)
    (he : ∀ p q a b, f p a = f q b ↔ c p a = c q b) :
    ∃ T : Triangulation X ι, T.complex = panelComplex s ∧
      ∀ p a, (T.homeomorph (f p a)).val = c p a := by
  have hv (i : ι) : {p | i ∈ s p}.Finite := by
    have hm (p : P) (hp : i ∈ s p) : ∃ a, c p a = barycenter {i} := by
      change barycenter {i} ∈ range (c p)
      rw [hr]
      exact closedFace_mono (Finset.singleton_subset_iff.mpr hp)
        (barycenter_mem _ (Finset.singleton_nonempty _))
    by_cases h : {p | i ∈ s p}.Nonempty
    · obtain ⟨p,hp⟩ := h
      obtain ⟨a,ha⟩ := hm _ hp
      refine (hl.point_finite (f p a)).subset ?_
      intro q hq
      obtain ⟨b,hb⟩ := hm _ hq
      exact ⟨b,(he _ _ _ _).mpr (hb.trans ha.symm)⟩
    exact (Set.not_nonempty_iff_eq_empty.mp h).symm ▸ finite_empty
  have hm (p : P) (a : D p) : c p a ∈ realization (panelComplex s) :=
    (mem_panelRealization_iff s _).mpr ⟨p,(hr p) ▸ mem_range_self a⟩
  let g := fun (p : P) (a : D p) => (⟨_,hm p a⟩ : realization (panelComplex s))
  have hg (p : P) : Continuous (g p) := (hc p).subtype_mk _
  have hl' : LocallyFinite (fun p => range (g p)) := by
    intro x
    obtain ⟨i,hi⟩ := near (x := x)
    refine ⟨_,hi,(hv i).subset ?_⟩
    rintro p ⟨_,⟨a,rfl⟩,ha⟩
    exact star_mem ha ((hr p) ▸ mem_range_self a)
  let F : C(Sigma D, X) := ⟨fun a => f a.1 a.2,continuous_sigma hf⟩
  let G : C(Sigma D, realization (panelComplex s)) := ⟨fun a => g a.1 a.2,continuous_sigma hg⟩
  have hF : IsQuotientMap F := by
    refine (closed_sum hf hl).isQuotientMap F.continuous ?_
    intro x
    obtain ⟨p,a,rfl⟩ := hcover x
    exact ⟨⟨p,a⟩,rfl⟩
  have hG : IsQuotientMap G := by
    refine (closed_sum hg hl').isQuotientMap G.continuous ?_
    intro x
    obtain ⟨p,hp⟩ := (mem_panelRealization_iff s _).mp x.property
    rw [← hr p] at hp
    obtain ⟨a,ha⟩ := hp
    exact ⟨⟨p,a⟩,Subtype.ext ha⟩
  have hFG : ∀ a b, F a = F b ↔ G a = G b := by
    rintro ⟨p,a⟩ ⟨q,b⟩
    exact (he p q a b).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let e : Quotient (Setoid.ker F) ≃ₜ Quotient (Setoid.ker G) :=
    Homeomorph.Quotient.congrRight hFG
  let H := hF.homeomorph.symm.trans (e.trans hG.homeomorph)
  refine ⟨⟨_,H,locally_finite_faces hv⟩,rfl,?_⟩
  intro p a
  change (H (F ⟨p,a⟩)).val = _
  have heq : hF.homeomorph.symm (F ⟨p,a⟩) = Quotient.mk _ ⟨p,a⟩ :=
    hF.homeomorph.symm_apply_apply (Quotient.mk _ ⟨p,a⟩)
  simp only [H,Homeomorph.trans_apply,heq]
  rfl

end PanelGluing
end ANNS.ChapterIII.Triangulations
