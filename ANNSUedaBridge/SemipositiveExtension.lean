module

public import ANNSUedaBridge.SemipositiveTransfer

/-! # ANNS V.2.1. Locality of semipositivity for effective Cartier divisors of compact support. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIII ANNS.ChapterIII.Plurisubharmonic
namespace ANNS.ChapterV.DiscWeights
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4600
variable {X : Type} [TopologicalSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
    {Z : Set X} {J : Type} {D : Divisor E Z J}
    {U V W : Set X} {x : X} {u v : X → ℝ} {c : ℝ}
local notation "Iₑ" => 𝓘(ℂ,E)
local notation "Iᵣ" => 𝓘(ℝ,E)
variable {φ θ : J → X → ℝ} {i j : J}

namespace Divisor

def Semipositive (D : Divisor E Z J) (hz : IsClosed Z) : Prop :=
  ∃ w : Option J → X → ℝ, Weights (D.complete hz) univ w

def Near (D : Divisor E Z J) : Prop :=
  ∃ (U : Set X) (φ : J → X → ℝ), IsOpen U ∧ Z ⊆ U ∧ Weights D U φ

theorem Semipositive.near {hz : IsClosed Z} (h : D.Semipositive hz) : D.Near := by
  obtain ⟨w,h⟩ := h
  exact ⟨univ,w ∘ some,isOpen_univ,subset_univ _,fun i => h.potential (some i),
    fun i j => h.law (some i) (some j)⟩

end Divisor

variable [T2Space X] [FiniteDimensional ℂ E]

/-- The weight in the added frame is constant outside a compact subset of
the input neighborhood. All original weights are unchanged near the center. -/
theorem extend_2_1 (hc : IsCompact Z) (ho : IsOpen U) (hz : Z ⊆ U) (h : Weights D U φ) :
    ∃ (w : Option J → X → ℝ) (V K : Set X) (c : ℝ),
      IsOpen V ∧ Z ⊆ V ∧ V ⊆ interior K ∧ IsCompact K ∧ K ⊆ U ∧
      Weights (D.complete hc.isClosed) univ w ∧
      (∀ i, EqOn (w (some i)) (φ i) (D.patch i ∩ V)) ∧
      EqOn (w none) (D.psi φ) (V \ Z) ∧ ∀ x ∉ K, w none x = c := by
  let _ := ChartedSpace.locallyCompactSpace E X
  obtain ⟨u,K,c,hK,hs,hi,hp,he,hf⟩ := Potential.extend hc (D.charts_open.inter ho)
    (subset_inter D.cover hz) (h.psh ho) (h.diverges ho hz)
  obtain ⟨W,hw,hz',he'⟩ := eventually_punctured.mp he
  let V := W ∩ interior K
  have hv : IsOpen V := hw.inter isOpen_interior
  have ha : Z ⊆ V := subset_inter hz' hi
  have hb : K ⊆ U := hs.trans inter_subset_right
  have ht : V ⊆ U := inter_subset_right.trans (interior_subset.trans hb)
  have hn : EqOn u (D.psi φ) (V \ Z) := fun y hy => he' y ⟨hy.1.1,hy.2⟩
  exact ⟨join (D.replace φ u) u,V,K,c,hv,ha,inter_subset_right,hK,hb,
    h.global hc.isClosed hv ha ht hn hp,h.preserved ht hn,hn,hf⟩

theorem proposition_2_1 (D : Divisor E Z J) (hc : IsCompact Z) :
    D.Semipositive hc.isClosed ↔ D.Near := by
  refine ⟨Divisor.Semipositive.near,?_⟩
  rintro ⟨U,φ,ho,hz,h⟩
  obtain ⟨w,_,_,_,_,_,_,_,_,hw,_⟩ := extend_2_1 hc ho hz h
  exact ⟨w,hw⟩

end
end ANNS.ChapterV.DiscWeights
