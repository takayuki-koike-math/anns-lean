import ANNS.ChapterIII.UedaEstimate

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2400000
open AlgebraicGeometry CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame RankDescent OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech ANNS.ChapterIII.UedaEstimate.Bundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext realModule
variable {X : TopCat.{0}} {J : Type} {U : J → Opens X}
variable (B : ComplexGeometry.Atlas X) {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i)) (hu : iSup U = ⊤)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Class X ℝ ≃ₗ[ℝ] E)
variable {D : ℝ} (hD : Larger e.toLinearMap D)

example (s : CechSign.C (X := X) M U 0) :
    differential M U s = d (CechSign.ab (X := X) M) U 0 s := rfl

example (a : Edges U Torus) (p : Presents (R := B.object) b hu a)
    (s : Cochains M U 0) (i j : J) (x : ↥(U i ⊓ U j)) :
    oneValues B b (differential M U s) (i,j) x.val =
      transition a i j x.val * zeroValues B b s j x.val - zeroValues B b s i x.val :=
  actual_delta B b hu p s i j x

example (a : Edges U Torus) (p : Presents (R := B.object) b hu a) (n : Modules.Invertible M) :
    sheafI B.object (classOf hu a p.closed) = lineClass M n :=
  presentation_picard b hu p n

variable [CompactSpace X] [T2Space X] [ConnectedSpace X]

example :
    ∃ (n : ℕ) (e : Class X ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (D K : ℝ),
      Larger e.toLinearMap D ∧ 0 < K ∧ Estimate B hu e.toLinearMap D K :=
  estimate_exists B hu

include hD in
example :
    ∃ K : ℝ, 0 < K ∧
      ∀ (M : Modules.Mod B.object.space.toRingedSpace) (n : Modules.Invertible M)
        (t : ∀ i, Triv M (U i) 1), SpaceBundle.Flat.Compatible B.object (frames B hu t) →
      ∃! (c : Class X Torus), sheafI B.object c = lineClass M n ∧
        ∀ (g : Cochains M U 1) (s : Cochains M U 0),
          boundedOne B (frames B hu t).line.frame g → differential M U s = g →
          boundedZero B (frames B hu t).line.frame s ∧
          quotientDistance e.toLinearMap D 0 c * normZero B (frames B hu t).line.frame s ≤
            K * normOne B (frames B hu t).line.frame g :=
  uniform_unique B hu hD
