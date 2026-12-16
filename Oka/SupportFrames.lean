module

public import Oka.SupportCompact
public import Oka.CutBoundedCover

/-! Shrinking around the compact part of a fibre meeting the support, with arbitrary local chart requirements. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} A.R} {N : SheafOfModules.{0} R}

variable [T2Space X] [LocallyCompactSpace X]



theorem ProperSupport.cover_with (a : Atlas A) (h : ProperSupport f N)
    (P : Opens X → Prop) (hP : ∀ x : X, ∃ L : Opens X, x ∈ L ∧ SteinOpen A L ∧ P L)
    (p : Y) : ∃ C : SteinPair A p, C.Covers f N ∧ ∀ i, P (C.large i) := by
  let Z := moduleSupport N ∩ f ⁻¹' {p}
  have hc : IsCompact Z := h.compact (isCompact_singleton (x := p))
  have ex (x : Z) : ∃ L S : Opens X, SteinOpen A L ∧ SteinOpen A S ∧ x.val ∈ S ∧
      IsCompact (closure (S : Set X)) ∧ closure (S : Set X) ⊆ L ∧ P L := by
    obtain ⟨L,hx,hl,hp⟩ := hP x
    obtain ⟨K,hK,hi,hk⟩ := exists_compact_subset L.isOpen hx
    obtain ⟨S,i,hs,he⟩ := a x ⟨interior K,isOpen_interior⟩ hi
    have le : closure (S : Set X) ⊆ K :=
      closure_minimal (fun _ hx => interior_subset (i hx)) hK.isClosed
    exact ⟨L,S,hl,he,hs,hK.of_isClosed_subset isClosed_closure le,le.trans hk,hp⟩
  choose L S hl hs hm hk hi hF using ex
  obtain ⟨s,he⟩ := hc.elim_finite_subcover (fun x => (S x : Set X)) (fun x => (S x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩)
  obtain ⟨V,hv,hV⟩ := h.neighbourhood (y := p) (s.sup S) (by
    intro x hx hf
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (he (show x ∈ Z from ⟨hx,hf⟩))
    exact (show S y ≤ s.sup S from Finset.le_sup hy) hxy)
  exact ⟨⟨Z,s,L,S,hl,hs,hk,hi,V,hv⟩,hV,hF⟩

theorem ProperSupport.cover (a : Atlas A) (h : ProperSupport f N) (p : Y) :
    ∃ C : SteinPair A p, C.Covers f N := by
  obtain ⟨C,hC,_⟩ := h.cover_with a (fun _ => True) (fun x => by
    obtain ⟨V,_,hv,hs⟩ := a x ⊤ trivial
    exact ⟨V,hv,hs,trivial⟩) p
  exact ⟨C,hC⟩

namespace Cut.Supported
open Montel
variable [SecondCountableTopology X] [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]

theorem graph_input (g : Map A B f) (a : Atlas A) (hf : ProperSupport f M)
    (hM : Coherent A.R M) {bs : Smooth B} (r : Base bs) (p : Y) :
    ∃ C : SteinPair A p, C.Covers f M ∧ Input bs C g M := by
  obtain ⟨C,hC,e⟩ := hf.cover_with a (fun L => Nonempty (Frame A M L) ∧ Bound A L) (fun x => by
    obtain ⟨D,hd,⟨F⟩⟩ := frames_near a.coherent hM x
    obtain ⟨L,i,hx,hl,bd⟩ := bounded_stein a x hd
    exact ⟨L,hx,hl,⟨F.shrink i⟩,bd⟩) p
  obtain ⟨context⟩ := scalar_context a
  let _ : Charts.Context A := context
  obtain ⟨T⟩ := Charts.system a hM
  refine ⟨C,hC,local_input (S := T.induced bs g) r C ?_ ?_⟩
  · rintro U L ⟨i,m⟩ k H _ hc hi
    let F := (e i).1.some
    obtain ⟨d,hd⟩ := (e i).2 U m
    exact T.compact_rows hM F.gen H (place H hd).some (F.z m) k hc hi
  · rintro U L ⟨i,m⟩ k H H' s h
    obtain ⟨d,hd⟩ := (e i).2 U m
    exact T.module_graph (e i).1.some a.coherent hM hd H H' m h

end Cut.Supported

end Oka.Grauert
