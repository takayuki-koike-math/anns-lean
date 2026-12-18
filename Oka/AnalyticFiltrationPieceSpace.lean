module

public import Oka.AnalyticFiltrationBoundary
public import Oka.AnalyticSpaceOpenRestriction

/-! Open restrictions of reduced strata and the analytic spaces representing connected pieces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 245000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

namespace Stratum
variable (A : Stratum X E L)

theorem connected_space (c : _root_.IsConnected L) : ConnectedSpace A.space := by
  have b : _root_.IsConnected (range A.map.base) := A.range_map.symm ▸ c
  let _ := isConnected_iff_connectedSpace.mp b
  let e := A.embedding.toHomeomorph.symm
  exact e.surjective.connectedSpace e.continuous

theorem cut (w : ∀ z ∈ A.domain, R A.ambient A.inclusion z)
    (i : F ⊆ L) (h : ∀ x ∈ F, ∀ᶠ y in 𝓝 x, y ∈ E → y ∈ F) :
    ∃ B : Stratum X E F, (∀ z ∈ B.domain, R B.ambient B.inclusion z) ∧
      ∃ j : B.space ⟶ A.space, OpenImmersion j ∧ j ≫ A.map = B.map := by
  have o : IsOpen (A.inclusion.base ⁻¹' F) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    filter_upwards [(A.inclusion.base.hom.continuous.tendsto z).eventually
      (h (A.inclusion.base z) hz)] with y k
    exact k (A.covers.le (mem_range_self y))
  let V : Opens A.ambient := ⟨_,o⟩
  have a : V ≤ A.domain := by
    intro z m
    obtain ⟨u,l,e⟩ := A.image.ge (i m)
    exact A.closed.closed.injective e ▸ l
  have e : A.inclusion.base '' (V : Set A.ambient) = F := by
    apply Subset.antisymm
    · rintro _ ⟨z,t,rfl⟩
      exact t
    intro x t
    obtain ⟨z,_,rfl⟩ := A.image.ge (i t)
    exact ⟨z,t,rfl⟩
  refine ⟨⟨A.ambient,A.inclusion,A.closed,A.covers,A.reduced,V,e⟩,
    fun z k => w z (a k),OpenPart.restrict a,OpenPart.restrict_open a,?_⟩
  exact OpenPart.restrict_comp_assoc a A.inclusion

end Stratum

theorem General.pieces (s : General X R) (v : Stratified X H) :
    ∃ (P : AnalyticFiltration X)
      (A : ∀ i : P.Index, Stratum X (P.level i.1) (P.piece i)),
      P.Compatible ∧ P.Adapted H ∧ (∀ i, (A i).Regular) ∧
      ∀ i, ∀ z ∈ (A i).domain, R (A i).ambient (A i).inclusion z := by
  obtain ⟨P,B,t,w⟩ := ((s.and (general_regular X)).and (general_constant v)).compatible
  have b : P.Adapted H := fun n => (B n).locally (fun z h => (w n z h).2)
  choose A r _ using fun i : P.Index =>
    (B i.1).cut (R := fun Z g z => R Z g z ∧ IsRegularLocalRing (Z.LocalRing z))
      (fun z h => (w i.1 z h).1) (P.piece_le i) (fun _ h => t.near h)
  exact ⟨P,A,t,b,fun i => (A i).regular_iff.mpr (fun z h => (r i z h).2),
    fun i z h => (r i z h).1⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
