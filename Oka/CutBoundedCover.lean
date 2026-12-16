module

public import Oka.CutModuleGraph

/-! The finite cover near the fibre can be chosen with both a local free resolution and a local dimension bound. The resulting Čech estimates are unconditional. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Stein.Open Montel
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {M : SheafOfModules.{0} A.R}
open Cartan
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (g : Map A B f) (a : Atlas A) (b : Atlas B)
variable (hf : IsProperMap f) (hM : Coherent A.R M)




omit [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem bounded_cover (a : Atlas A) (hm : Coherent A.R M)
    (h : IsProperMap f) (p : Y) : ∃ C : PairCover A f p, ∀ i, Nonempty (Frame A M (C.large i)) ∧ Bound A (C.large i) := by
  have hc : IsCompact (Fiber f p) := h.isCompact_preimage (isCompact_singleton (x := p))
  have ex (x : Fiber f p) : ∃ L S : Opens X, SteinOpen A L ∧ SteinOpen A S ∧ x.val ∈ S ∧
      IsCompact (closure (S : Set X)) ∧ closure (S : Set X) ⊆ L ∧ Nonempty (Frame A M L) ∧ Bound A L := by
    obtain ⟨D,hd,⟨F⟩⟩ := frames_near a.coherent hm x
    obtain ⟨L,e,hx,hl,bd⟩ := bounded_stein a x hd
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset L.isOpen hx
    obtain ⟨S,i,hs,he⟩ := a x ⟨interior K,isOpen_interior⟩ hi
    have le : closure (S : Set X) ⊆ K :=
      closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed
    exact ⟨L,S,hl,he,hs,hK.of_isClosed_subset isClosed_closure le,le.trans hk,⟨F.shrink e⟩,bd⟩
  choose L S hl hs hm hk hi hF using ex
  obtain ⟨s,he⟩ := hc.elim_finite_subcover (fun x => (S x : Set X)) (fun x => (S x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩)
  obtain ⟨V,hv,hV⟩ := neighbourhood (p := p) (D := s.sup S) h (by
    intro x
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (he x.property)
    exact (show S y ≤ s.sup S from Finset.le_sup hy) hxy)
  exact ⟨⟨Fiber f p,s,L,S,hl,hs,hk,hi,V,hv,hV⟩,hF⟩



include a hf hM in
theorem graph_input {bs : Smooth B} (R : Base bs) (p : Y) :
    ∃ C : PairCover A f p, Input bs C g M := by
  obtain ⟨C,e⟩ := bounded_cover a hM hf p
  obtain ⟨context⟩ := scalar_context a
  let _ : Charts.Context A := context
  obtain ⟨T⟩ := Charts.system a hM
  refine ⟨C,local_input (S := T.induced bs g) R C ?_ ?_⟩
  · rintro U L ⟨i,m⟩ k H _ hc hi
    let F := (e i).1.some
    obtain ⟨d,hd⟩ := (e i).2 U m
    exact T.compact_rows hM F.gen H (place H hd).some (F.z m) k hc hi
  · rintro U L ⟨i,m⟩ k H H' s h
    obtain ⟨d,hd⟩ := (e i).2 U m
    exact T.module_graph (e i).1.some a.coherent hM hd H H' m h

end Oka.Grauert.Cut
