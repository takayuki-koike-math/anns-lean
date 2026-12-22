module

public import ANNSUedaBridge.FormalIVNeighbour
public import ANNSUedaBridge.FormalSpaceDefinition

/-! # ANNS IV.2.14. Sections with germs in an ideal sheaf -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

namespace Near
variable {R : LocRingSpC} {K L : Set R.space} {U V : Opens R.space} {x : R.space}
variable (J : DefiningIdeal R)

/-- Ideal determined by the restrictions on all stalks in K. -/
def idealOn (K : Set R.space) : Ideal (Sec R K) :=
  ⨅ p : K, (J.atPoint p.val).comap (ev p.property)

theorem mem_ideal {a : Sec R K} :
    a ∈ idealOn J K ↔ ∀ x (hx : x ∈ K), ev hx a ∈ J.atPoint x := by
  rw [idealOn,Submodule.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h p => h _ p.property⟩

theorem ofOpen_mem (i : K ⊆ (U : Set R.space)) {s : Ringed.Sections R.space U}
    (h : s ∈ J.onOpen U) : ofOpen i s ∈ idealOn J K :=
  (mem_ideal J).mpr fun _ hy => J.germ_mem (i hy) h

theorem shrink_ideal (i : K ⊆ (U : Set R.space)) (s : Ringed.Sections R.space U)
    (h : ofOpen i s ∈ idealOn J K) :
    ∃ (W : Opens R.space) (j : W ≤ U), K ⊆ (W : Set R.space) ∧
      R.space.presheaf.map (homOfLE j).op s ∈ J.onOpen W := by
  have u := (mem_ideal J).mp h
  obtain ⟨W,j,t,e⟩ := neighbourhood
    (p := fun y hy => germAt R hy s ∈ J.atPoint y)
    (fun x hx => StalkComparison.nearby J (i hx) (u x hx)) i
  refine ⟨W,j,t,(J.onOpen_iff _).mpr fun y => ?_⟩
  rw [germAt_res]
  exact e _ y.property

theorem ideal_rep {s : Sec R K} (h : s ∈ idealOn J K) :
    ∃ (U : Opens R.space) (i : K ⊆ (U : Set R.space)) (f : Ringed.Sections R.space U),
      f ∈ J.onOpen U ∧ ofOpen i f = s := by
  obtain ⟨V,j,t,rfl⟩ := rep s
  obtain ⟨U,l,i,z⟩ := shrink_ideal J j t h
  exact ⟨U,i,_,z,restrict_res i l t⟩

end Near

end ANNS.ChapterIV.SteinLimit
