module

public import ANNS.ChapterIII.UedaFlatEstimate

/-! # ANNS III.2.204. Every compatible flat frame has exactly one character and a common bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.UedaEstimate.Bundle

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {J : Type} {U : J → Opens X}
variable (B : ComplexGeometry.Atlas X)
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i)) {a : Edges U Torus}
attribute [local instance] Cech.realModule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ : Class X ℝ →ₗ[ℝ] E} {D : ℝ}

open RankDescent

variable [CompactSpace X] [T2Space X]

theorem flat_unique (n : Modules.Invertible M) (v : SpaceBundle.Flat.Structure B.object M 1) :
    ∃! c : Class X Torus, sheafI B.object c = lineClass M n := by
  let := Serre.compact_countable B
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  exact (sheaf_unique (example_2_31_i B.manifold) n).mp ⟨v⟩

theorem uniform_unique [ConnectedSpace X] (hu : iSup U = ⊤) (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M : Modules.Mod B.object.space.toRingedSpace) (n : Modules.Invertible M)
        (t : ∀ i, Triv M (U i) 1), SpaceBundle.Flat.Compatible B.object (frames B hu t) →
      ∃! (c : Class X Torus), sheafI B.object c = lineClass M n ∧
        ∀ (g : Cochains M U 1) (s : Cochains M U 0),
          boundedOne B (frames B hu t).line.frame g → differential M U s = g →
          boundedZero B (frames B hu t).line.frame s ∧
          quotientDistance φ D 0 c * normZero B (frames B hu t).line.frame s ≤
            K * normOne B (frames B hu t).line.frame g := by
  obtain ⟨K,hK,k⟩ := uniform B hu hD
  refine ⟨K,hK,?_⟩
  intro M n t u
  obtain ⟨c,hc,r⟩ := flat_unique B n ⟨one_pos,frames B hu t,u⟩
  exact ⟨c,⟨hc,k M n t u c hc⟩,fun z h => r z h.1⟩

end ANNS.ChapterIII.UedaEstimate.Bundle
