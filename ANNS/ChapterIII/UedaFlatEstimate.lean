module

public import ANNS.ChapterIII.UedaLineEstimate
public import ANNS.ChapterIII.SerreCompactFiniteness

/-! # ANNS III.2.204. Uniformity on all unitary flat structures trivialized on the prescribed opens -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

abbrev frames (hu : iSup U = ⊤) (t : ∀ i, Triv M (U i) 1) : Frames M 1 :=
  ⟨J,U,hu,t⟩

variable [CompactSpace X] [T2Space X]

theorem identifies (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)
    (n : Modules.Invertible M) (c : Class X Torus)
    (hc : sheafI B.object c = lineClass M n) : c = classOf hu a p.closed := by
  let := Serre.compact_countable B
  let : CompactSpace B.object.space := (inferInstance : CompactSpace X)
  exact sheaf_injective (example_2_31_i B.manifold)
    (hc.trans (presentation_picard b hu p n).symm)

theorem Estimate.apply {hu : iSup U = ⊤} {K : ℝ} (l : Estimate B hu φ D K)
    (n : Modules.Invertible M) (t : ∀ i, Triv M (U i) 1)
    (u : SpaceBundle.Flat.Compatible B.object (frames B hu t)) (c : Class X Torus)
    (hc : sheafI B.object c = lineClass M n) (g : Cochains M U 1) (s : Cochains M U 0)
    (hg : boundedOne B (frames B hu t).line.frame g) (hs : differential M U s = g) :
    boundedZero B (frames B hu t).line.frame s ∧
      quotientDistance φ D 0 c * normZero B (frames B hu t).line.frame s ≤
        K * normOne B (frames B hu t).line.frame g := by
  let v : SpaceBundle.Flat.Structure B.object M 1 := ⟨one_pos,frames B hu t,u⟩
  obtain ⟨a,p⟩ := structure_presents v
  rw [identifies B (frames B hu t).line.frame hu p n c hc]
  exact l M _ a p g s hg hs

/-- The same K works simultaneously for all invertible sheaves and all compatible
unitary trivializations on the prescribed opens. The unitary class is specified
only through its image in Pic. -/
theorem uniform [ConnectedSpace X] (hu : iSup U = ⊤) (hD : Larger φ D) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M : Modules.Mod B.object.space.toRingedSpace) (n : Modules.Invertible M)
        (t : ∀ i, Triv M (U i) 1), SpaceBundle.Flat.Compatible B.object (frames B hu t) →
      ∀ (c : Class X Torus), sheafI B.object c = lineClass M n →
      ∀ (g : Cochains M U 1) (s : Cochains M U 0),
        boundedOne B (frames B hu t).line.frame g → differential M U s = g →
        boundedZero B (frames B hu t).line.frame s ∧
          quotientDistance φ D 0 c * normZero B (frames B hu t).line.frame s ≤
            K * normOne B (frames B hu t).line.frame g := by
  obtain ⟨K,hK,k⟩ := estimate B hu hD
  exact ⟨K,hK,fun _ n t u c hc g s => Estimate.apply B k n t u c hc g s⟩

end ANNS.ChapterIII.UedaEstimate.Bundle
