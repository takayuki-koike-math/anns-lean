module

public import ANNSUedaBridge.FormalIVFacePropagation
public import ANNSUedaBridge.FormalIVPropagationTransfer

/-! # ANNS IV.2.14. Local triangulations adapted simultaneously to K and the regular locus -/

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

open ANNS.SimplicialStars ANNS.ChapterIII.Triangulations
open CWBridge FiniteLift
variable {ι : Type} {T : Triangulation X ι} {s t : Finset ι}
variable [T2Space X]

/-- A chart in a prescribed neighbourhood. There is no global compatibility
condition on the triangulations as the neighbourhood shrinks. -/
def Fitted (K G : Set X) (x : X) : Prop :=
  ∀ W ∈ 𝓝 x, ∃ (D : Set X) (j : D → X), IsOpenEmbedding j ∧
    ∃ p : D, j p = x ∧ range j ⊆ W ∧ ∃ κ : Type, ∃ T : Triangulation D κ,
      OnFaces T (j ⁻¹' K) ∧ ∀ {u v}, Shared T u v → j u ∈ G → j v ∈ G

theorem Fitted.propagates (f : Fitted K G x) : Propagates K G x := by
  intro W w
  obtain ⟨D,j,e,p,rfl,l,κ,T,k,g⟩ := f W w
  have t := along k (G := j ⁻¹' G) g p
  obtain ⟨V,v,o,u⟩ := mem_nhds_iff.mp t
  refine ⟨j '' V,e.isOpenMap.image_mem_nhds (o.mem_nhds u),?_⟩
  intro B h b
  have d (z : D) : z ∈ closure (j ⁻¹' G ∩ j ⁻¹' B) ↔ j z ∈ closure (G ∩ B) := by
    rw [← preimage_inter,← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous]
    rfl
  have a : ∀ z ∈ j ⁻¹' K, ∀ᶠ q in 𝓝 z, q ∈ j ⁻¹' G → Stable (j ⁻¹' G) (j ⁻¹' B) q := by
    intro r kr
    filter_upwards [(e.continuous.tendsto r).eventually (h _ kr (l ⟨r,rfl⟩))] with s hs
    exact fun r' => (hs r').pull e.continuous
  rintro _ ky ⟨r,hr,rfl⟩ c
  exact b ((d p).mp (v hr ky (j ⁻¹' B) a ((d r).mpr c)))

end Along

end ANNS.ChapterIV.SteinLimit
