module

public import ANNS.ChapterIII.MeshStable

/-! # Locally finite gluing of the simplices unchanged from some stage onward -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}

namespace Adaptive

open Nested CWBridge Descent

variable {T U : Triangulation X X} {x y : X} {s t r : Finset X} {G : Set (Set X)}
    {σ τ : Finset (Finset X)} {w z : Finset X → ℝ}

variable [Nonempty X] {L : ℕ → Triangulation X X} {m n : ℕ}

namespace LimitPanels

variable {V : Set X} (hv : ⋃₀ G ⊆ V) (ho : ∀ x ∈ V, ∃ O ∈ G, O ∈ 𝓝 x)


def Family (L : ℕ → Triangulation X X) (G : Set (Set X)) :=
  {s : Finset X | ∃ n, Fixed (L n) G s}

def index (p : Family L G) := p.property.choose

omit [Nonempty X] in
theorem fixed (p : Family L G) : Fixed (L (index p)) G p.val := p.property.choose_spec

include hv in
def point (p : Family L G) (z : closedFace p.val) : V := by
  let T := L (index p)
  let v : realization T.complex := ⟨_,_,(fixed p).1,z.property⟩
  refine ⟨T.homeomorph.symm v,hv ((fixed p).small.inside ?_)⟩
  change (T.homeomorph (T.homeomorph.symm v)).val ∈ closedFace p.val
  rw [Homeomorph.apply_symm_apply]
  exact z.property

omit [Nonempty X] in
theorem continuous_point (p : Family L G) : Continuous (point hv p) :=
  ((L (index p)).homeomorph.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

omit [Nonempty X] in
theorem value (p : Family L G) (z : closedFace p.val) :
    ((L (index p)).homeomorph (point hv p z).val).val = z.val := by
  unfold point
  simp

theorem later (h : Stages L G) (p : Family L G) (z : closedFace p.val) (hn : index p ≤ n) :
    ((L n).homeomorph (point hv p z).val).val = z.val := by
  have hm : (point hv p z).val ∈ patch (L (index p)) p.val := by
    change ((L (index p)).homeomorph _).val ∈ closedFace p.val
    rw [value]
    exact z.property
  exact ((h.persists hn (fixed p)).2 _ hm).trans (value hv p z)

include hv ho in
theorem covers (h : Stages L G) (x : V) : ∃ p z, point (L := L) hv p z = x := by
  obtain ⟨n,hn⟩ := h.stabilizes (ho x.val x.property)
  obtain ⟨s,hs,hm⟩ := ((L n).homeomorph x.val).property
  have hf := hn s hs hm
  let p : Family L G := ⟨s,n,hf⟩
  let z : closedFace p.val := ⟨_,hm⟩
  let m := max n (index p)
  refine ⟨p,z,Subtype.ext ((L m).homeomorph.injective (Subtype.ext ?_))⟩
  exact (later hv h p z (le_max_right ..)).trans ((h.persists (le_max_left ..) hf).2 _ hm).symm

include hv ho in
theorem locally_finite (h : Stages L G) : LocallyFinite (fun p => range (point (L := L) hv p)) := by
  intro x
  obtain ⟨n,W,hw,F,hF⟩ := h.finite_stable (ho x.val x.property)
  have hh := F.finite_toSet.biUnion (t := fun s => (s.val.powerset : Set (Finset X)))
    (fun _ _ => Finset.finite_toSet _)
  refine ⟨Subtype.val ⁻¹' W,continuous_subtypeVal.continuousAt.preimage_mem_nhds hw,
    (hh.preimage (f := fun p : Family L G => p.val) Subtype.val_injective.injOn).subset ?_⟩
  rintro p ⟨_,⟨z,rfl⟩,hz⟩
  let m := max n (index p)
  have hl : index p ≤ m := le_max_right ..
  have hn : n ≤ m := le_max_left ..
  have hp := (h.persists hl (fixed p)).1
  obtain ⟨s,hs,he⟩ := h.coface hn hp.1
  have hm : (point hv p z).val ∈ patch (L m) p.val := by
    change ((L m).homeomorph _).val ∈ closedFace p.val
    rw [later hv h p z hl]
    exact z.property
  obtain ⟨hf,a,ha,rfl⟩ := hF _ hs _ hz (he hm)
  obtain ⟨y,hy⟩ := exists_interior hp.1
  have he' := he hy.1
  have hy' : y ∈ patch (L m) a.val := by
    change ((L m).homeomorph y).val ∈ closedFace a.val
    rw [(h.persists hn hf).2 _ he']
    exact he'
  exact mem_iUnion₂.mpr ⟨a,ha,Finset.mem_powerset.mpr (hy.mono hy')⟩

end LimitPanels
end Adaptive
end ANNS.ChapterIII.Triangulations
