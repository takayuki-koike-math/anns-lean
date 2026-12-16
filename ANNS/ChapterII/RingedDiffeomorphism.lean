module

public import ANNS.ChapterII.RingedRecovery
public import Mathlib.Geometry.Manifold.Diffeomorph

/-! # II.3.97. LocRingSpC isomorphisms of smooth manifolds and diffeomorphisms -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open scoped ContDiff Manifold

namespace Functions
variable {X Y : TopCat.{0}} {P : Functions X} {Q : Functions Y}

def underlyingEquiv (e : P.object ≅ Q.object) : X ≃ Y where
  toFun := base e.hom
  invFun := base e.inv
  left_inv x := congrArg (fun f : P.object ⟶ P.object ↦ base f x) e.hom_inv_id
  right_inv y := congrArg (fun f : Q.object ⟶ Q.object ↦ base f y) e.inv_hom_id

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H X] [ChartedSpace H' Y]

def smoothIso (e : Diffeomorph I J X Y ∞) :
    (smooth I X).object ≅ (smooth J Y).object where
  hom := smoothMap e.contMDiff
  inv := smoothMap e.symm.contMDiff
  hom_inv_id := morphism_ext (TopCat.ext fun x ↦ e.symm_apply_apply x)
  inv_hom_id := morphism_ext (TopCat.ext fun y ↦ e.apply_symm_apply y)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    [IsManifold I ∞ X] [IsManifold J ∞ Y]

def diffeomorphism (e : (smooth I X).object ≅ (smooth J Y).object) :
    Diffeomorph I J X Y ∞ :=
  ⟨underlyingEquiv e,smooth_of_morphism e.hom,smooth_of_morphism e.inv⟩

def example_3_97_iso : Diffeomorph I J X Y ∞ ≃
    ((smooth I X).object ≅ (smooth J Y).object) where
  toFun := smoothIso
  invFun := diffeomorphism
  left_inv _ := rfl
  right_inv _ := Iso.ext (morphism_ext rfl)

end Functions
end ANNS.ChapterII.Ringed
