module

public import ANNS.ChapterI.GreeneRegions

/-! # An open cover with finitely many enlarged chart domains meeting each compactum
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


abbrev Label :=
  {p : Finset C.Index × Finset C.Index // p.2.card ≤ n ∧ (C.region u p.1 p.2).Nonempty}

def piece (b : C.Label u) := C.region u b.val.1 b.val.2
def colour (b : C.Label u) : Fin (n+1) := ⟨b.val.2.card,b.property.1.trans_lt (Nat.lt_succ_self _)⟩

theorem piece_open (b : C.Label u) : IsOpen (C.piece u b) := C.region_open u _ _

theorem cover (hr : C.Regular u) : ⋃ b,C.piece u b = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨P,T,ht,hx⟩ := C.regions_cover u hr x
  exact mem_iUnion.mpr ⟨⟨(P,T),ht,x,hx⟩,hx⟩

theorem separate (a b : C.Label u) (he : C.colour u a = C.colour u b)
    (hne : a ≠ b) : Disjoint (C.piece u a) (C.piece u b) := by
  refine disjoint_left.mpr fun x ha hb ↦ hne (Subtype.ext ?_)
  have h := C.label_unique u ha hb (congrArg Fin.val he)
  exact Prod.ext h.1 h.2

def pivot (b : C.Label u) : C.Index := b.property.2.some_mem.1.choose
theorem subdomain (b : C.Label u) : C.piece u b ⊆ C.domain (C.pivot u b) :=
  fun _ hx ↦ C.controls u hx (.inl b.property.2.some_mem.1.choose_spec)

theorem finiteness (hk : IsCompact K) :
    {b : C.Label u | (C.domain (C.pivot u b) ∩ K).Nonempty}.Finite := by
  classical
  let active (K : Set M) := {i | (C.domain i ∩ K).Nonempty}
  let L := ⋃ i ∈ active K,closure (C.domain i)
  have hl : IsCompact L := (C.finite.finite_nonempty_inter_compact hk).isCompact_biUnion
    (fun i _ ↦ C.small i)
  have hf : (active L).Finite := C.finite.finite_nonempty_inter_compact hl
  let W := hf.toFinset.powerset
  refine ((W.finite_toSet.prod W.finite_toSet).preimage
    (show InjOn (Subtype.val : C.Label u → _) _ from Subtype.val_injective.injOn)).subset ?_
  intro b hb
  obtain ⟨x,hx⟩ := b.property.2
  have hlx : x ∈ L := mem_iUnion₂.mpr ⟨_,hb,subset_closure (C.subdomain u b hx)⟩
  have h (i) (hi : i ∈ b.val.1 ∨ i ∈ b.val.2) : i ∈ hf.toFinset :=
    hf.mem_toFinset.mpr ⟨x,C.controls u hx hi,hlx⟩
  exact ⟨Finset.mem_powerset.mpr (fun i hi ↦ h i (.inl hi)),
    Finset.mem_powerset.mpr (fun i hi ↦ h i (.inr hi))⟩

end RoomCover

end ANNS.GreeneWu
