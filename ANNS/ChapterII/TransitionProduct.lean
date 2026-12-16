module

public import ANNS.ChapterII.TransitionLift
public import ANNS.ChapterI.LineCanonical

/-! # Mini-Exercise II.3.88(ii). The isomorphism with the product over X -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

open Function Set Bundle Topology
namespace ANNS.ChapterII.Transition
open ANNS.AlgebraicTopology ANNS.LineClass CousinData CousinData.Flat SimplicialStars

variable {X : Type} [TopologicalSpace X]

def productChart (X : Type) [TopologicalSpace X] : Trivialization ℂ (Prod.fst : X × ℂ → X) where
  toOpenPartialHomeomorph := (Homeomorph.refl _).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := (univ_prod_univ).symm
  proj_toFun _ _ := rfl

def productAtlas (X : Type) [TopologicalSpace X] :
    Atlas Unit X (X × ℂ) ℂˣ ℂ Prod.fst where
  trivialization _ := productChart X
  cover _ := ⟨(),trivial⟩
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuousOn_const
  transition_formula _ _ _ _ _ _ := by rw [one_smul]; rfl

section
variable [PathConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space X] [ParacompactSpace X]
    [Module.Finite ℤ (IntegralSingularHomology X 1)]
    [Module.IsTorsionFree ℤ (IntegralSingularHomology X 1)]

/-- The product chart and the flat atlas are isomorphic as continuous line bundles,
including the compatibility with scalar multiplication in local coordinates. -/
theorem product_of_simple_neighborhoods (b : X) (h : SimpleNeighborhoods X)
    (P : Presented X ℂˣ ℂ) : P.space.atlas.Isomorphic (productAtlas X) := by
  let T := localPaths b h
  let ρ := P.monodromy b
  let Q := T.bundle ρ ℂ
  have hPQ : P.Isomorphic Q := (P.iso_iff Q b).mpr
    ((conjugate_iff_eq b ℂˣ _ _).mpr (T.monodromy_bundle ρ).symm)
  obtain ⟨f,hf,he⟩ := split_suspension T ρ
  have hQ : GaugeRelated (productAtlas X).cocycle Q.space.atlas.cocycle := by
    let D : Change (productAtlas X).cocycle Q.space.atlas.cocycle X :=
      ⟨T.U,T.opened,T.cover,fun _ ↦ (),id,fun _ _ _ ↦ trivial,fun _ ↦ Subset.rfl,f,hf⟩
    refine ⟨D,fun i j x hi hj ↦ ?_⟩
    change f i x * 1 * (f j x)⁻¹ = _
    rw [mul_one,← div_eq_mul_inv]
    exact he i j x hi hj
  obtain ⟨e,h₁,h₂,_⟩ := hPQ
  exact P.space.atlas.isomorphic_of_gauge _ ((P.space.atlas.gauge_of_isomorphic Q.space.atlas
    ⟨e,h₁,h₂⟩).trans hQ.symm)

end
end ANNS.ChapterII.Transition
