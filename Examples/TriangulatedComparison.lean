import ANNS.ChapterII.ConvexGoodComparison
import ANNS.ChapterII.GoodDegreeAtlas

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.SimplicialStars

noncomputable section
attribute [local instance] has_ext

universe u

variable {X : TopCat.{u}} {ι : Type u} (T : Triangulation X ι)
    (G : Type u) [AddCommGroup G]

-- The open stars give a Leray cover for every coefficient group.
example : Leray (GX X G) (stars T) := stars_leray T G

-- The two routes from the cover to ordinary singular cohomology agree.
example (q : ℕ) (x : Hc (GX X G) (stars T) q) :
    proposition_3_81 T G q (leg (GX X G).obj q (stars_cover T) x) =
      proposition_3_81_stars T G q x := proposition_3_81_leg T x

-- A single formula also evaluates the comparison on a loop in any flat atlas.
open ANNS.CousinData ANNS.ChapterII.Transition.FlatClass

example {Y : TopCat.{0}} {J K : Type} (T' : Triangulation Y J)
    {B : Type} [CommGroup B] [TopologicalSpace B] (c : Cocycle K Y B) (h : c.IsFlat)
    {F : Type} [MulAction B F] [FaithfulSMul B F]
    {y : Y} (i : K) (hi : y ∈ c.U i) (γ : Path y y) :
    (DegreeOne.loopValue γ (Additive B) (proposition_3_81 T' (Additive B) 1 (cech c h))).toMul =
      (c.flatMonodromy (F := F) h i hi (Flat.classOf γ))⁻¹ :=
  remark_3_85_evaluation c h T' i hi γ
