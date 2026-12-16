import ANNS.ChapterII.GeometricPicSmoothFlat

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Modules Ringed.Descent
open Ringed.FramePullback (picMap power)
open Ringed.GeometricPic.Continuous (CT)
open Ringed.GeometricPic.Smooth (CM)
open OrderedCech.Comparison
open ANNS.AlgebraicTopology
open scoped Manifold ContDiff

universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) {M : Modules.Mod Y}

-- Functoriality of the comparison on the actual pulled-back module.
example (h : Modules.Invertible M) :
    picMap f (lineClass M h) = lineClass ((inverse f).obj M) (FramePullback.invertible f h) :=
  FramePullback.picMap_apply f h

example (p : Pic Y) :
    remark_3_104 X (picMap f p) =
      BaseMap.pullGlobal f.hom.base (FramePullback.onUnits f) 1 (remark_3_104 Y p) :=
  FramePullback.natural f p

-- The ranks need not be constant or bounded.
example [∀ y : Y, Nontrivial (Y.presheaf.stalk y)] [∀ x : X, Nontrivial (X.presheaf.stalk x)]
    (h : FiniteLocallyFree M) (x : X) :
    Twist.rank (FramePullback.finite f h) x = Twist.rank h (f.hom.base x) :=
  FramePullback.rank_at f h x

example {S T : TopCat.{0}} [T2Space S] [ParacompactSpace S] [T2Space T] [ParacompactSpace T]
    (g : T ⟶ S) (p : Pic (CT S)) :
    GeometricPic.Continuous.chern T (picMap (GeometricPic.Continuous.morphism g) p) =
      BaseMap.pullConstant g ℤ 2 (GeometricPic.Continuous.chern S p) :=
  GeometricPic.Continuous.chern_natural g p

-- Here flat means locally constant changes of coordinates, as in II.3.88.
example {S : TopCat.{0}} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S] [FiniteDimensional ℝ H]
    [T2Space S] [SigmaCompactSpace S] [Module.Finite ℤ (IntegralSingularHomology S 1)]
    {L : Modules.Mod (CM H S)} (h : Modules.Invertible L) :
    GeometricPic.Smooth.AdmitsFlat L ↔
      ∃ n : ℕ, 0 < n ∧ Nonempty (power L n ≅ InternalHom.scalars (CM H S)) :=
  GeometricPic.Smooth.flat_iff_power h
