module

public import ANNS.ChapterIII.ConeDominance
public import ANNS.ChapterIII.BasedGermMap
public import ANNS.ChapterIII.ConeSign

/-! # ANNS III.2.68. The coordinate germs and the two transverse factors of the covering -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace QuadraticCone

open Atlas AnalyticGeometry AnalyticGeometry.Dimension AnalyticGeometry.Fractions
open AnalyticGeometry.LocalEquation
open QuotientCoherence (germAt)
open scoped nonZeroDivisors ENat

open AnalyticGeometry.Cartier AnalyticGeometry.Cartier.Pullback AnalyticGeometry.Cartier.Puncture

abbrev germ (p : X.space) (i : Fin 3) : LocalRing X p :=
  germAt X (U := ⊤) (x := p) trivial (coordinate i)

theorem coordinate_value (p : X.space) (i : Fin 3) : X.germValue p (germ p i) = point p i :=
  value i p

theorem unit_coordinate (p : X.space) (i : Fin 3) (hi : point p i ≠ 0) :
    IsUnit (germ p i) := by
  by_contra hn
  exact hi ((coordinate_value p i).symm.trans ((X.germValue_eq_zero p _).mpr hn))

theorem formula (i : Fin 3) (w : H 2) (f : Node.A.Ring ⊤)
    (he : ∀ u : H 2, Φ u i = f.val ⟨u,trivial⟩) :
    sharp coverMap w (germ (π w) i) =
      germAt P (U := ⊤) (x := w) trivial f := by
  have hf : coverMap.val.c.app (op ⊤) (coordinate i) = f := by
    apply ReducedFunctions.ext (example_2_31_i Node.A.manifold)
      (Components.manifold_reduced Node.A.manifold)
    intro p
    refine (LocRingSpC.remark_3_95 coverMap (V := ⊤) p (coordinate i)).trans ?_
    refine (value i (π p.val)).trans ?_
    rw [point_pi,he]
    exact (Atlas.value (A := Node.A) f ⟨_,trivial⟩).symm
  exact (sharp_germ (φ := coverMap) w (U := ⊤) trivial (coordinate i)).trans
    (congrArg (germAt P (U := ⊤) (x := w) trivial) hf)

theorem x_sq (w : H 2) :
    sharp coverMap w (germ (π w) 0) = Node.parameter w 0 ^ 2 :=
  (formula 0 w (Node.coord 0 ^ 2) (fun _ ↦ rfl)).trans
    (map_pow (germAt P (U := ⊤) (x := w) trivial) _ 2)

theorem y_sq (w : H 2) :
    sharp coverMap w (germ (π w) 1) = Node.parameter w 1 ^ 2 :=
  (formula 1 w (Node.coord 1 ^ 2) (fun _ ↦ rfl)).trans
    (map_pow (germAt P (U := ⊤) (x := w) trivial) _ 2)

theorem z_mul (w : H 2) :
    sharp coverMap w (germ (π w) 2) = Node.parameter w 0 * Node.parameter w 1 :=
  (formula 2 w (Node.coord 0 * Node.coord 1) (fun _ ↦ rfl)).trans
    (map_mul (germAt P (U := ⊤) (x := w) trivial) _ _)

end QuadraticCone

end ANNS.ChapterIII.ComplexGeometry
