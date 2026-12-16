import ANNS.ChapterII.GeometricPicSections
import ANNS.ChapterII.GeometricPicSmoothFrames
import ANNS.ChapterII.InternalHomUnit

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open AlgebraicGeometry Ringed Ringed.Descent
open Ringed.GeometricPic.Continuous (CT continuousLines)
open Ringed.GeometricPic.Smooth (CM smoothLines toContinuous)
open ContinuousAtlas.Smooth (Presented)
open scoped Manifold ContDiff ContinuousAtlas

-- Units and the module dual of the structure sheaf play different roles.
example (X : RingedSpace) :
    InternalHom.dual (InternalHom.scalars X) ≅ InternalHom.scalars X :=
  InternalHom.dualScalars X

-- The actual line space, topological projection, and restriction of sections.
example (T : TopCat.{0}) :
    Pic (CT T) ≃+ LineClass.Lines T := continuousLines T

variable {T : TopCat.{0}} (c : CousinData.Presentation T ℂˣ ℂ)

example (U : Opens T) :
    Frame.sec (GeometricPic.Continuous.atlas c).moduleSheaf U ≃
      {s : U → c.Total // GeometricPic.Chart.OverBase c s ∧ Continuous s} :=
  GeometricPic.Continuous.sections c U

example :
    continuousLines T (ofData (GeometricPic.Continuous.atlas c)) = ContinuousAtlas.bundleClass c :=
  GeometricPic.Continuous.continuousLines_atlas c

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H T]
    [IsManifold 𝓘(ℝ,H) ∞ T] [FiniteDimensional ℝ H] [T2Space T] [SigmaCompactSpace T]

-- Forgetting smoothness is an isomorphism and leaves the same underlying line.
example (b : Presented H T) :
    toContinuous H T (ofData (GeometricPic.Smooth.atlas b)) =
      ofData (GeometricPic.Continuous.atlas b.val) :=
  GeometricPic.Smooth.toContinuous_atlas b

example [ParacompactSpace T] (p : Pic (CM H T)) :
    GeometricPic.Continuous.chern T (toContinuous H T p) = GeometricPic.Smooth.chern H T p :=
  GeometricPic.Smooth.chern_toContinuous p
