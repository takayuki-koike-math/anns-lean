module

public import Oka.CutFrameMaps

/-! Restriction on a quotient of finitely many copies of the function space is compact. Open mapping is applied on the larger open. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer SiteSections
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {M : SheafOfModules.{0} A.R}
variable {U V W L D : Opens X} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {g : I → Sec M U} {t : J → Row A.R I V} {i : V ≤ U}
open Montel
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (sm : Smooth A) (T : Topologies A M)



section
variable {E F E' F' : Type} [AddCommGroup E] [AddCommGroup F] [AddCommGroup E'] [AddCommGroup F']
variable {H : Space E} {H' : Space E'} {B : Space F} {B' : Space F'}
variable {q : E →+ F} {q' : E' →+ F'} {r : E → E'} {u : F → F'}

theorem CompactMap.descend (hr : CompactMap H H' r) (hq : H.cont B q)
    (hq' : H'.cont B' q') (hs : Function.Surjective q) (he : ∀ x, u (q x) = q' (r x)) :
    CompactMap B B' u := by
  let _ := H.metric
  let _ := H.iso
  let _ := H.complete
  let _ := H.separable
  let _ := H'.metric
  let _ := B.metric
  let _ := B.iso
  let _ := B.complete
  let _ := B'.metric
  obtain ⟨K,hK,e⟩ := hr
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨q' '' K,hK.image hq',mem_of_superset (Series.open_zero q hs hq hδ) ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hb hx,(he x).symm⟩

end

include sm in
theorem compact_span (h : Coherent A.R M) (hs : Spans M g)
    (H : SteinOpen A V) (H' : SteinOpen A L) (m : V ≤ U) (j : L ≤ V)
    (hc : IsCompact (closure (L : Set X))) (hi : closure (L : Set X) ⊆ V) :
    CompactMap (T.S V) (T.S L) (rest M j) := by
  have e : CompactMap (hol sm V) (hol sm L) (ρ A.R j) := hol_montel sm j H H' hc hi
  exact (e.pi I).descend (Frame.combine_cont sm g m (T.profile sm V))
    (Frame.combine_cont sm g (j.trans m) (T.profile sm L)) (span_solve H h hs m)
    (fun a => lin_cut g m a j)

variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}

theorem framed_cover (a : Atlas A) (hm : Coherent A.R M)
    (h : IsProperMap f) (p : Y) : ∃ C : PairCover A f p, ∀ i, Nonempty (Frame A M (C.large i)) := by
  have hc : IsCompact (Fiber f p) := h.isCompact_preimage (isCompact_singleton (x := p))
  have ex (x : Fiber f p) : ∃ L S : Opens X, SteinOpen A L ∧ SteinOpen A S ∧ x.val ∈ S ∧
      IsCompact (closure (S : Set X)) ∧ closure (S : Set X) ⊆ L ∧ Nonempty (Frame A M L) := by
    obtain ⟨D,hd,⟨F⟩⟩ := frames_near a.coherent hm x
    obtain ⟨L,e,hx,hl⟩ := a x D hd
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset L.isOpen hx
    obtain ⟨S,i,hs,he⟩ := a x ⟨interior K,isOpen_interior⟩ hi
    have le : closure (S : Set X) ⊆ K :=
      closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed
    exact ⟨L,S,hl,he,hs,hK.of_isClosed_subset isClosed_closure le,le.trans hk,⟨F.shrink e⟩⟩
  choose L S hl hs hm hk hi hF using ex
  obtain ⟨s,he⟩ := hc.elim_finite_subcover (fun x => (S x : Set X)) (fun x => (S x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩)
  obtain ⟨V,hv,hV⟩ := neighbourhood (p := p) (D := s.sup S) h (by
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (he x.property)
    exact (show S y ≤ s.sup S from Finset.le_sup hy) hxy)
  exact ⟨⟨Fiber f p,s,L,S,hl,hs,hk,hi,V,hv,hV⟩,hF⟩


end Oka.Grauert.Cut
