module

public import ANNS.ChapterIII.OhsawaVanishingEnds
public import ANNS.ChapterIII.DolbeaultIsomorphism

/-! # ANNS III.2.192. It suffices to solve for compactly supported currents with smooth data. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open Kazama.Potentials
open Set Function Filter
open scoped ContDiff Manifold Topology TensorProduct Bundle
open SheafModules.CompactSequence (outside reverse)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ} {Ω : Opens X}
variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

open NonnegativeCohomology

def CompactPrimitives : Prop :=
  ∀ v : (line A).Form ⊤ 0 1, v ∈ compactA (line A) b 0 1 → (line A).dbar ⊤ 0 1 v = 0 →
    ∃ u : (line A).CurrentForm ⊤ 0 0, u ∈ compactK (line A) b 0 0 ∧
      (line A).currentDbar ⊤ 0 0 u = (line A).embedForm ⊤ 0 1 v

theorem compact_criterion :
    CompactPrimitives b ↔ Subsingleton (Dolc (line A) b 0 1) := by
  constructor
  · intro h
    have zero (x : Dolc (line A) b 0 1) : x = 0 := by
      refine Quotient.inductionOn x ?_
      intro z
      let P := line A
      change classOf (dc P b 0) (dc_square P b 0) 1 z = 0
      apply (toCurrentsC P b 0 1).injective
      have hzero : toCurrentsC P b 0 1 0 = 0 := (toCurrentsC P b 0 1).toAddEquiv.map_zero
      rw [current_classC,hzero]
      have q : (line A).dbar ⊤ 0 1 z.val.val = 0 :=
        congrArg Subtype.val (show dc P b 0 1 z.val = 0 from z.property)
      obtain ⟨u,k,e⟩ := h z.val.val z.val.property q
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨u,k⟩,Subtype.ext (Subtype.ext e)⟩
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩
  intro h v k dv
  obtain ⟨u,e⟩ := primitive_of_subsingleton (dc (line A) b 0)
    (dc_square (line A) b 0) 0 ⟨v,k⟩ (Subtype.ext dv)
  refine ⟨_,(embed_compact b u.val).mpr u.property,?_⟩
  rw [embedForm_dbar]
  exact congrArg ((line A).embedForm ⊤ 0 1) (congrArg Subtype.val e)

omit [SigmaCompactSpace X] in
theorem extension_of_compact_primitives {b : A.Pure n} [SigmaCompactSpace ↥Ω]
    (h : CompactPrimitives (Atlas.open_pure b Ω))
    (t : _root_.IsPreconnected (Ω : Set X)) (l : IsCompact (closure (Ω : Set X)))
    (w : (frontier (Ω : Set X)).Nonempty) :
    (∀ K : Set X, ∀ k : IsCompact K, K ⊆ Ω → NoCompactComponent Ω K → Extension A Ω k) ∧
      _root_.IsConnected (frontier (Ω : Set X)) :=
  from_vanishing (b:=b) ((compact_criterion (Atlas.open_pure b Ω)).mp h) t l w

end ANNS.ChapterIII.Ohsawa.Hartogs

