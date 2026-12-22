module

public import ANNSUedaBridge.FinitePanels

/-! # ANNS IV.2.27. Closed Čech cocycles in degree one. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open scoped Manifold ContDiff
open Functions
variable {X : Type} [TopologicalSpace X] {C : Set X}

variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
namespace Panels
variable (D : Panels C)

abbrev Edges := ∀ i j, space (D.patch i ⊓ D.patch j)

def atPoint (i j : Fin D.size) (x : X) (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) :
    D.Edges →L[ℂ] ℂ where
  toFun a := ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩ (a i j)
  map_add' a b := map_add _ (a i j) (b i j)
  map_smul' z a := map_smul (ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩) z (a i j)
  cont := (ev (U := D.patch i ⊓ D.patch j) x ⟨hi,hj⟩).continuous.comp
    ((continuous_apply j).comp (continuous_apply i))

def cycles : Submodule ℂ D.Edges where
  carrier := {a | ∀ i j k x (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) (hk : x ∈ D.patch k),
    D.atPoint i j x hi hj a + D.atPoint j k x hj hk a = D.atPoint i k x hi hk a}
  zero_mem' := by
    intro i j k x hi hj hk
    simp only [map_zero,add_zero]
  add_mem' {a b} ha hb := by
    intro i j k x hi hj hk
    simp only [map_add]
    rw [add_add_add_comm,ha i j k x hi hj hk,hb i j k x hi hj hk]
  smul_mem' z a ha := by
    intro i j k x hi hj hk
    simp only [map_smul,← smul_add,ha i j k x hi hj hk]

theorem cycles_closed : IsClosed (D.cycles : Set D.Edges) := by
  change IsClosed {a : D.Edges | ∀ i j k x (hi : x ∈ D.patch i) (hj : x ∈ D.patch j)
    (hk : x ∈ D.patch k),D.atPoint i j x hi hj a + D.atPoint j k x hj hk a = D.atPoint i k x hi hk a}
  simp only [ofPred_forall]
  iterate 7 (apply isClosed_iInter; intro)
  exact isClosed_eq ((D.atPoint _ _ _ _ _).continuous.add (D.atPoint _ _ _ _ _).continuous)
    (D.atPoint _ _ _ _ _).continuous

end Panels

end
end ANNS.ChapterIV.JetTopology
