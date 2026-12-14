module

public import ANNS.ChapterI.MonoSuffices

/-! # A flat isomorphism intertwines actual endpoint transport
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function Set Topology Bundle
open scoped Classical
universe u v w

namespace ANNS.CousinData.Atlas

variable {X G F ι κ α E E' : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [TopologicalSpace F] [MulAction G F] [FaithfulSMul G F] [TopologicalSpace E]
  [TopologicalSpace E'] {p : E → X} {q : E' → X}
  [ContinuousSMul G F] (A : Atlas ι X E G F p) (B : Atlas κ X E' G F q)
  (hc : A.cocycle.IsFlat) (hd : B.cocycle.IsFlat)

open Flat
open ANNS.CoveringNaturality

theorem onDiscrete_over (f : E ≃ₜ E') (hf : ∀ z, q (f z) = p z) :
    (B.cocycle.discrete hd).projection ∘ A.onDiscrete B hc hd f =
      (A.cocycle.discrete hc).projection := by
  funext z
  rw [Function.comp_apply,← B.forgetDiscrete_over]
  simp only [onDiscrete,Equiv.trans_apply,Equiv.apply_symm_apply,Homeomorph.coe_toEquiv,
    hf,A.forgetDiscrete_over]

theorem onDiscrete_coord (f : E ≃ₜ E') (hf : ∀ z, q (f z) = p z)
    (D : Change A.cocycle B.cocycle α) (h : A.ActsBy B f D)
    (ht : Continuous (A.onDiscrete B hc hd f)) (a : α) (x : X) (hx : x ∈ D.W a)
    (z : (A.cocycle.discrete hc).projection (F := DiscreteCopy F) ⁻¹' {x}) :
    (B.cocycle.discrete hd).fiberCoordinate (D.r a) (D.right a hx)
        (fiberMap ⟨_,ht⟩ (A.onDiscrete_over B hc hd f hf) x z) =
      (WithTopology.toTopology ⊥ (D.ψ a x) : DiscreteCopy G) •
        (A.cocycle.discrete hc).fiberCoordinate (D.l a) (D.left a hx) z := by
  let s := (A.cocycle.discrete hc).fiberCoordinate (F := DiscreteCopy F) (D.l a) (D.left a hx)
  let t := (B.cocycle.discrete hd).fiberCoordinate (F := DiscreteCopy F) (D.r a) (D.right a hx)
  obtain ⟨v,rfl⟩ := s.symm.surjective z
  change t _ = _ • s (s.symm v)
  rw [s.apply_symm_apply,← t.eq_symm_apply]
  exact Subtype.ext (A.onDiscrete_lift B hc hd f D h a x hx v.ofTopology)

theorem conjugate_of_flatIsomorphic {x : X} (i : ι) (j : κ) (hi : x ∈ A.cocycle.U i)
    (hj : x ∈ B.cocycle.U j) (h : A.FlatIsomorphic B hc hd) :
    Conjugate (A.cocycle.flatMonodromy (F := F) hc i hi)
      (B.cocycle.flatMonodromy (F := F) hd j hj) := by
  obtain ⟨f,hf,⟨D,hD⟩,ht⟩ := h
  obtain ⟨a,ha⟩ := D.cover x
  let g := (B.cocycle.discrete hd).transition j (D.r a) x *
    WithTopology.toTopology ⊥ (D.ψ a x) * (A.cocycle.discrete hc).transition (D.l a) i x
  let f' : C(A.cocycle.DiscreteTotalSpace (F := F) hc,
    B.cocycle.DiscreteTotalSpace (F := F) hd) := ⟨_,ht⟩
  have hp : (B.cocycle.discrete hd).projection ∘ f' =
      (A.cocycle.discrete hc).projection := A.onDiscrete_over B hc hd f hf
  have hg (z : (A.cocycle.discrete hc).projection (F := DiscreteCopy F) ⁻¹' {x}) :
      (B.cocycle.discrete hd).fiberCoordinate j hj (fiberMap f' hp x z) =
        g • (A.cocycle.discrete hc).fiberCoordinate i hi z := by
    rw [(B.cocycle.discrete hd).fiberCoordinate_change j (D.r a) hj (D.right a ha),
      A.onDiscrete_coord B hc hd f hf D hD ht a x ha z,
      (A.cocycle.discrete hc).fiberCoordinate_change (D.l a) i (D.left a ha) hi]
    simp only [g,mul_smul]
  refine ⟨discreteGroupEquiv G g,fun p ↦ ?_⟩
  have hm := (A.cocycle.discrete hc).monodromy_conjugate_of_bundleMap
    (B.cocycle.discrete hd) f' hp i j hi hj g hg p.unop.unop
  exact congrArg (discreteGroupEquiv G) hm

/-- ANNS I.7.31 (i) ↔ (ii). Faithfulness suffices. No local simple
connectivity is needed for uniqueness up to flat isomorphism. -/
theorem lemma_7_31_iff [IsTopologicalGroup G] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {x : X} (i : ι) (j : κ)
    (hi : x ∈ A.cocycle.U i) (hj : x ∈ B.cocycle.U j) :
    A.FlatIsomorphic B hc hd ↔
      Conjugate (A.cocycle.flatMonodromy (F := F) hc i hi)
        (B.cocycle.flatMonodromy (F := F) hd j hj) :=
  ⟨A.conjugate_of_flatIsomorphic B hc hd i j hi hj,
    A.flatIsomorphic_of_conjugate B hc hd i j hi hj⟩

end ANNS.CousinData.Atlas
