module

public import ANNS.ChapterIII.FiberModuliRate
public import ANNS.ChapterIII.FiberPrimitiveCriterion
public import ANNS.ChapterII.GoodOpenAcyclic

/-! # ANNS III.2.207–208. Distance comparison on the prescribed finite good covering, allowing empty charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}
variable {F₁ F₂ : I → I → X → ℂ → ℂ} {l : I → I → X → ℂ}
variable {b₀ : ℤ → I → X → ℂ}
variable {δ : ℕ → ℝ} {k : ℕ → ℕ} {ρ R S : ℝ} {m : ℕ}

theorem connected_meet (g : Good U) {q : ℕ} (t : Fin (q+1) → I) :
    _root_.IsPreconnected (meet U t : Set X) := by
  by_cases h : (meet U t : Set X).Nonempty
  · let : ContractibleSpace (meet U t) := g.contractible_meet q t h
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  rw [Set.not_nonempty_iff_eq_empty.mp h]
  exact isPreconnected_empty

theorem connected_patch (g : Good U) (i : I) :
    _root_.IsPreconnected (U i : Set X) := by
  have e : meet U (fun _ : Fin (0+1) => i) = U i :=
    le_antisymm (fun _ h => h 0) (fun _ h _ => h)
  rw [← e]
  exact connected_meet g _

abbrev Active (U : I → Opens X) := {i // (U i : Set X).Nonempty}
abbrev active (U : I → Opens X) (i : Active U) := U i.val

def discard (U : I → Opens X) : OrderedCech.Refinement U (active U) :=
  ⟨Subtype.val,fun _ => le_rfl⟩

theorem active_cover (hu : iSup U = ⊤) : iSup (active U) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show y ∈ iSup U by rw [hu];trivial)
  exact Opens.mem_iSup.mpr ⟨⟨i,y,hi⟩,hi⟩

theorem samples (g : Good U) : Samples (discard U) :=
  fun t => ⟨_,refine_le (discard U) t,le_rfl,connected_meet g _⟩

theorem active_distance (a : Edges U Torus) :
    distance U (transition a) ≤ distance (active U)
      (transition (pull (GX X Torus).obj (discard U) 1 a)) := by
  obtain ⟨h,v,hv,k⟩ := minimum (unitary (pull (GX X Torus).obj (discard U) 1 a))
  let w (i : I) := if hi : (U i : Set X).Nonempty then v ⟨i,hi⟩ else 1
  refine distance_le ⟨h,w,fun i => ?_,?_⟩
  · unfold w
    split
    · exact hv _
    exact norm_one
  intro i j x hi hj
  let s : Active U := ⟨i,x,hi⟩
  let t : Active U := ⟨j,x,hj⟩
  have d := k s t x hi hj
  rw [transition,refine_value (discard U) a s t x hi hj] at d
  change ‖transition a i j x * w j - w i‖ ≤ _
  rw [show w i = v s from dite_eq_left ⟨x,hi⟩,show w j = v t from dite_eq_left ⟨x,hj⟩]
  exact d

attribute [local instance] realModule

theorem upper [Finite I] (hu : iSup U = ⊤) (g : Good U)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Class X ℝ ≃ₗ[ℝ] E)
    {D : ℝ} (hd : Larger e.toLinearMap D) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : Edges U Torus) (ha : Closed a),
      distance U (transition a) ≤ K * quotientLength e.toLinearMap D (classOf hu a ha) := by
  let := Fintype.ofFinite (Active U)
  have rep := (samples g).represents hu (active_cover hu) (DegreeOne.trivializing_of_good g)
  have c : ∀ i, _root_.IsConnected (active U i : Set X) :=
    fun i => ⟨i.property,connected_patch g i.val⟩
  obtain ⟨K,hK,k⟩ := reverse_distance c rep e hd
  refine ⟨K,hK,fun a ha => (active_distance a).trans ?_⟩
  have h := k _ (refine_closed (discard U) ha)
  rw [refine_class] at h
  exact h

end ANNS.ChapterIII.FiberExpansion.Sharp


