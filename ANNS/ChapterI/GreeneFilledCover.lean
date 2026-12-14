module

public import ANNS.ChapterI.GreeneFamilies

/-! # Covering a manifold by n+1 locally finite families of disjoint nonseparating continua
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

namespace RoomCover
variable {n : ℕ} [ChartedSpace (Chart n) M] (C : RoomCover n M)
variable (u : C.Index → ℝ)


variable [T2Space M] [SigmaCompactSpace M] [LocallyCompactSpace M] [LocallyPathConnectedSpace M] [PreconnectedSpace M]
    [NoncompactSpace M]

theorem families (hr : C.Regular u) :
    ∃ S : Fin (n+1) → Set (Set M),(∀ j,Admissible (S j)) ∧ (∀ j,Separated (S j)) ∧
      ∀ x,∃ j,x ∈ ⋃₀ (S j) := by
  have hp (x : M) : {b | x ∈ C.piece u b}.Finite :=
    (C.finiteness u (isCompact_singleton (x := x))).subset
      (fun b hb ↦ ⟨x,C.subdomain u b hb,rfl⟩)
  obtain ⟨F,hf,hc,h⟩ := exists_iUnion_eq_closed_subset (C.piece_open u) hp (C.cover u hr)
  have hk (b) : IsCompact (F b) :=
    (C.small _).of_isClosed_subset (hc b)
      ((h b).trans ((C.subdomain u b).trans subset_closure))
  choose L hl using fun b ↦ compact_pieces (hk b) (C.piece_open u b) (h b)
  choose S hs ht hd using fun j ↦ (C.admissible u hl j).maxima (C.family_nested u hl j)
  refine ⟨S,hs,ht,fun x ↦ ?_⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (show x ∈ ⋃ b,F b by rw [hf]; trivial)
  obtain ⟨D,hD,hx⟩ := mem_sUnion.mp ((hl b).cover hb)
  exact ⟨C.colour u b,hd _ (mem_sUnion.mpr ⟨fill D,⟨b,rfl,D,hD,rfl⟩,subset_fill D hx⟩)⟩

end RoomCover

end ANNS.GreeneWu
