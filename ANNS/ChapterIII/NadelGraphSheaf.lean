module

public import ANNS.ChapterIII.NadelGraphSpace
public import ANNS.ChapterIII.DolbeaultLinearSheaves

/-! # ANNS III.2.135. The sheaves of the weighted complex and global exactness -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
variable (ha : IncreasesTo g a s)


def graphForms (p q : ℕ) : LinearOpenPresheaf.{0,0} X where
  obj U := ModuleCat.of ℂ (graphSpace g h ha U p q)
  restriction _ _ i := graphRestrict g h ha p q i
  restriction_refl _ _ := rfl
  restriction_comp _ _ _ _ _ _ := rfl

def graphDiff (p q : ℕ) : LinearOpenPresheaf.Hom (graphForms g h ha p q)
    (graphForms g h ha p (q+1)) where
  component U := graphD g h ha U p q
  natural _ _ _ _ := rfl

def includeGraph (p q : ℕ) : LinearOpenPresheaf.Hom (graphForms g h ha p q)
    (Dolbeault.Kforms P p q) where
  component U := (graphSpace g h ha U p q).subtype
  natural _ _ _ _ := rfl

theorem graph_square (U : Opens X) (p q : ℕ) (v : graphSpace g h ha U p q) :
    graphD g h ha U p (q+1) (graphD g h ha U p q v) = 0 :=
  Subtype.ext (P.currentDbar_square v.val)

theorem graph_glues (p q : ℕ) :
    LocalDeRham.Glues (X := TopCat.of X) (graphForms g h ha p q) := by
  apply (ANNS.ChapterII.definition_3_50_gluing _).mpr
  intro ι Q v hv
  change ι → Opens X at Q
  change ∀ j,graphSpace g h ha (Q j) p q at v
  have he : Display.Agrees Q (fun i => (v i).val) :=
    fun i j => congrArg Subtype.val (hv i j)
  obtain ⟨w,hw,huniq⟩ := Display.glue Q _ he
  have hm : w ∈ graphSpace g h ha (iSup Q) p q := by
    constructor
    · apply weighted_of_local g h
      intro x hx
      obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
      refine ⟨Q j,le_iSup Q j,hj,?_⟩
      rw [hw]
      exact (v j).property.1
    · apply weighted_of_local g h
      intro x hx
      obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
      refine ⟨Q j,le_iSup Q j,hj,?_⟩
      rw [P.currentDbar_restrict,hw]
      exact (v j).property.2
  refine ⟨⟨w,hm⟩,fun i => Subtype.ext (hw i),fun z hz => ?_⟩
  exact Subtype.ext (huniq _ (fun i => congrArg Subtype.val (hz i)))

theorem graph_global (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (T : graphSpace g h ha ⊤ n (q+1))
    (hz : graphD g h ha ⊤ n (q+1) T = 0) :
    ∃ v, graphD g h ha ⊤ n q v = T := by
  have h₀ : P.currentDbar ⊤ n (q+1) T.val = 0 := congrArg Subtype.val hz
  obtain ⟨v,hv,he⟩ := global_exact g h hg hφ hc hp hs reg T.property.1 h₀
  exact ⟨⟨v,hv,he.symm ▸ T.property.1⟩,Subtype.ext he⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
