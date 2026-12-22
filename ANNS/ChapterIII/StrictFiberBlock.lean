module

public import ANNS.ChapterIII.StrictFiberWindow

/-! # ANNS III.2.71–72. Two blocks of coordinates on an arbitrary open part of a product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

open LocalCoordinates LocalComparison Atlas ANNS.ChapterIII.ComplexTangent
open IdentityGluing
attribute [local instance] OpenLift.incl_open
variable {m r n : ℕ} {Ω : Opens (H m)} {Δ : Opens (H r)} {U : Opens (H (m+r))}

/-- An open part of a product of two Euclidean domains. -/
structure Block (Ω : Opens (H m)) (Δ : Opens (H r)) (U : Opens (H (m+r))) : Prop where
  left : ∀ z : U, Slice.first m r z.val ∈ Ω
  right : ∀ z : U, Slice.last m r z.val ∈ Δ

def box (Ω : Opens (H m)) (Δ : Opens (H r)) : Opens (H (m+r)) :=
  ⟨Slice.blocks m r ⁻¹' ((Ω : Set (H m)) ×ˢ (Δ : Set (H r))),
    (Ω.isOpen.prod Δ.isOpen).preimage (Slice.blocks m r).continuous⟩

theorem productBlock (Ω : Opens (H m)) (Δ : Opens (H r)) : Block Ω Δ (box Ω Δ) :=
  ⟨fun p => p.property.1,fun p => p.property.2⟩

theorem fullBlock (U : Opens (H (m+r))) :
    Block (⊤ : Opens (H m)) (⊤ : Opens (H r)) U := ⟨fun _ => trivial,fun _ => trivial⟩

variable (b : Block Ω Δ U)

def Block.fst : model U ⟶ model Ω :=
  toModel (domain U).modeled (fun i : Fin m => coord U (i.castAdd r))
    (fun z => by
      have e : tuple (R := model U) (fun i : Fin m => coord U (i.castAdd r)) z =
          Slice.first m r (show U from z).val := funext fun i => coord_value z (i.castAdd r)
      rw [e]
      exact b.left z)

def Block.snd : model U ⟶ model Δ :=
  toModel (domain U).modeled (fun i : Fin r => coord U (Fin.natAdd m i))
    (fun z => by
      have e : tuple (R := model U) (fun i : Fin r => coord U (Fin.natAdd m i)) z =
          Slice.last m r (show U from z).val := funext fun i => coord_value z (Fin.natAdd m i)
      rw [e]
      exact b.right z)

theorem Block.pull_fst (i : Fin m) : pull b.fst (coord Ω i) = coord U (i.castAdd r) :=
  toModel_pull _ _ _ _

theorem Block.pull_snd (i : Fin r) : pull b.snd (coord Δ i) = coord U (Fin.natAdd m i) :=
  toModel_pull _ _ _ _

theorem Block.fst_base (z : U) :
    (show Ω from b.fst.val.base z).val = Slice.first m r z.val :=
  funext fun i => (base_coord b.fst z i).trans
    ((congrArg (fun s => (model U).germValue z (globalGerm (model U) z s)) (b.pull_fst i)).trans
      (coord_value z _))

theorem Block.snd_base (z : U) :
    (show Δ from b.snd.val.base z).val = Slice.last m r z.val :=
  funext fun i => (base_coord b.snd z i).trans
    ((congrArg (fun s => (model U).germValue z (globalGerm (model U) z s)) (b.pull_snd i)).trans
      (coord_value z _))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
