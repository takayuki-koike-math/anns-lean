module

public import ANNS.ChapterIII.PointLiftPanel

/-! # ANNS III.2.71–72. Equations of the morphism of a point chart as identities of sections -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open Atlas ChartModel

abbrev axis (D : Opens (H m)) (i : Fin m) : Sections (model D).space ⊤ := coord D i

theorem value_offset (p : Ω) (i : Fin m) (z : Ω) :
    (model Ω).germValue z (globalGerm (model Ω) z (offset p i)) = (z.val - p.val) i := by
  rw [offset,map_sub,map_sub]
  exact congrArg₂ (· - ·) (coord_value z i) (scalar_value (model Ω) z (p.val i))

theorem lead (p : D) (i : Fin (n+1)) :
    pull (enter p i ≫ (centered p).morphism) (offset p i) =
      axis (window p i) (Fin.last n) := by
  have h := (domain (window p i)).manifold
  apply ReducedFunctions.ext (example_2_31_i h) (Components.manifold_reduced h)
  intro z
  refine (value_pull _ z.val (offset p i)).trans ?_
  exact (value_offset _ _ _).trans ((formula p i z.val).1.trans
    (coord_value (Ω := window p i) z.val (Fin.last n)).symm)

theorem other (p : D) (i : Fin (n+1)) (j : Fin n) :
    pull (enter p i ≫ (centered p).morphism) (offset p (i.succAbove j)) =
      axis (window p i) (Fin.last n) * axis (window p i) j.castSucc := by
  have h := (domain (window p i)).manifold
  apply ReducedFunctions.ext (example_2_31_i h) (Components.manifold_reduced h)
  intro z
  rw [map_mul]
  refine (value_pull _ z.val (offset p _)).trans ?_
  refine (value_offset _ _ _).trans (((formula p i z.val).2 j).trans ?_)
  exact congrArg₂ (· * ·) (coord_value (Ω := window p i) z.val (Fin.last n)).symm
    (coord_value (Ω := window p i) z.val j.castSucc).symm

theorem offset_ext (h : IsComplexSpace R) (p : Ω) {f g : R ⟶ model Ω}
    (he : ∀ i, pull f (offset p i) = pull g (offset p i)) : f = g := by
  apply morphism_ext f g h.noetherian
  intro i
  have eq := he i
  unfold offset at eq
  have hf : pull f ((model Ω).scalar (p.val i)) = R.scalar (p.val i) := f.property _
  have hg : pull g ((model Ω).scalar (p.val i)) = R.scalar (p.val i) := g.property _
  rw [map_sub,map_sub,hf,hg] at eq
  exact sub_left_inj.mp eq

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
