module

public import ANNS.ChapterIII.FaceNeighborhoodBasis

/-! # ANNS IV.2.14. Propagation along a connected piece of the boundary of an open simplex -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open Filter Topology
namespace Along
variable {X : Type} [TopologicalSpace X] {x y : X}
variable {D G K B : Set X}

/-- Relative local constancy of the indicator of B on D at x. -/
def Stable (D B : Set X) (x : X) : Prop :=
  ∀ᶠ z in 𝓝 x, z ∈ D → (z ∈ B ↔ x ∈ B)

theorem Stable.restrict (h : Stable G B x) (i : D ⊆ G) : Stable D B x :=
  Eventually.mono h fun _ t a => t (i a)

theorem constant (d : IsPreconnected D) (h : ∀ x ∈ D, Stable D B x)
    (hx : x ∈ D) (hy : y ∈ D) (b : x ∈ B) : y ∈ B := by
  by_contra e
  let U := {z | z ∈ D → z ∈ B}
  let V := {z | z ∈ D → z ∉ B}
  have u (z) (a : z ∈ D) (m : z ∈ B) : z ∈ interior U :=
    mem_interior_iff_mem_nhds.mpr (Eventually.mono (h z a) fun _ r j => (r j).mpr m)
  have v (z) (a : z ∈ D) (m : z ∉ B) : z ∈ interior V :=
    mem_interior_iff_mem_nhds.mpr (Eventually.mono (h z a) fun _ r j => mt (r j).mp m)
  have l : D ⊆ interior U ∪ interior V := by
    intro z a
    exact (em (z ∈ B)).elim (fun m => .inl (u z a m)) (fun m => .inr (v z a m))
  obtain ⟨z,a,p,q⟩ := d (interior U) (interior V) isOpen_interior isOpen_interior
    l ⟨x,hx,u x hx b⟩ ⟨y,hy,v y hy e⟩
  exact (show z ∈ V from interior_subset q) a ((show z ∈ U from interior_subset p) a)

theorem near_closure (h : x ∈ closure D) {U : Set X} (u : U ∈ 𝓝 x) :
    ∃ z, z ∈ U ∧ z ∈ D := by
  obtain ⟨z,a,b⟩ := mem_closure_iff.mp h (interior U) isOpen_interior
    (mem_interior_iff_mem_nhds.mpr u)
  exact ⟨z,interior_subset a,b⟩

theorem close_piece (d : D ⊆ G)
    (basis : ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ D))
    (h : ∀ᶠ z in 𝓝 x, z ∈ G → Stable G B z) :
    Stable (closure D) (closure (D ∩ B)) x := by
  by_cases w : x ∈ closure (D ∩ B)
  · obtain ⟨V,v,i,t⟩ := basis _ h
    obtain ⟨z,b,e,m⟩ := near_closure w v
    have a : ∀ y ∈ V ∩ D, Stable (V ∩ D) B y := fun _ hy =>
      (show Stable G B _ from i hy.1 (d hy.2)).restrict (inter_subset_right.trans d)
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr v)] with y hy
    intro l
    refine iff_of_true ?_ w
    apply mem_closure_iff.mpr
    intro W hw k
    obtain ⟨u,⟨uw,uv⟩,ud⟩ := mem_closure_iff.mp l (W ∩ interior V)
      (hw.inter isOpen_interior) ⟨k,hy⟩
    exact ⟨u,uw,ud,constant t a ⟨b,e⟩ ⟨interior_subset uv,ud⟩ m⟩
  · exact (isClosed_closure.isOpen_compl.eventually_mem w).mono fun _ e _ => iff_of_false e w

/-- The neighbourhood V is chosen before B. Only local constancy along
the regular part G is assumed around the specified part of K. -/
def Propagates (K G : Set X) (x : X) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ V ∈ 𝓝 x, ∀ B : Set X,
    (∀ y ∈ K, y ∈ W → ∀ᶠ z in 𝓝 y, z ∈ G → Stable G B z) →
    x ∉ closure (G ∩ B) → ∀ y ∈ K, y ∈ V → y ∉ closure (G ∩ B)

end Along

end ANNS.ChapterIV.SteinLimit
