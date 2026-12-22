module

public import ANNS.ChapterIII.OhsawaBoundaryConnected
public import ANNS.ChapterIII.OpenRegularity

/-! # ANNS III.2.192. Passing from exterior germs on the open submanifold to ambient sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
open ComplexGeometry Filter Set Function
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {Ω W U : Opens X}
    {x y : X} {K C S : Set X} {f g : X → ℂ}
variable [T2Space X]

omit [T2Space X] in
theorem of_open (h : AtInfinity (A.openAtlas Ω) ⊤) : AtInfinity A Ω := by
  intro K k i f hf
  let L := (Subtype.val : ↥Ω → X) ⁻¹' K
  have l : IsCompact L := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    unfold L
    rwa [image_preimage_eq_of_subset (by rwa [Subtype.range_coe])]
  obtain ⟨u,d,C,t,_,e⟩ := h L l (fun _ _ => trivial) (f ∘ Subtype.val)
    (fun z hz => (Atlas.good_open (p:=z) (w:=f) (fun _ => rfl)).mpr
      (hf z.val ⟨z.property,hz.2⟩))
  let g (x : X) := if hx : x ∈ Ω then u ⟨x,hx⟩ else 0
  have g' (z : Ω) : g z = u z := dite_eq_left z.property
  refine ⟨g,fun y hy => (Atlas.good_open (p:=⟨y,hy⟩) g').mp (d _ trivial),
    _,t.image continuous_subtypeVal,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  intro y hy
  let z : Ω := ⟨y,hy.1⟩
  have n : z ∉ C := fun a => hy.2 ⟨z,a,rfl⟩
  exact (e (show z ∈ ((⊤ : Opens ↥Ω) : Set ↥Ω) \ C from ⟨trivial,n⟩)).trans (g' z).symm

theorem consequences (h : AtInfinity (A.openAtlas Ω) ⊤)
    (t : _root_.IsPreconnected (Ω : Set X)) (l : IsCompact (closure (Ω : Set X)))
    (w : (frontier (Ω : Set X)).Nonempty) :
    (∀ K : Set X, ∀ k : IsCompact K, K ⊆ Ω → NoCompactComponent Ω K → Extension A Ω k) ∧
    _root_.IsConnected (frontier (Ω : Set X)) :=
  ⟨fun _ => (of_open h).extension t w,(of_open h).frontier_connected t l w⟩

end ANNS.ChapterIII.Ohsawa.Hartogs

