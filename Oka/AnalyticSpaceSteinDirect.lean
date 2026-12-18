module

public import Oka.AnalyticSpaceSteinModel
public import Oka.EvaluatedDirect
public import Oka.EvaluatedQuotientCoordinates

/-! The structure sheaf of the middle space is the actual direct image. Its evaluation is obtained using the component quotient. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


namespace SteinModel
variable {W X Y Z : AnalyticSpace}
variable {q : X ⟶ W} {k : W ⟶ Y} {f : X ⟶ Y}
variable {I : Type} [Fintype I]
variable {V : Opens Y} {s : I → Coeff X.R (pre f.base V)}

abbrev middle (f : X ⟶ Y) := SteinFactor.Middle f.base

abbrev projection (f : X ⟶ Y) : TopCat.of X ⟶ TopCat.of (middle f) := SteinFactor.π f.base

abbrev base (f : X ⟶ Y) : TopCat.of (middle f) ⟶ TopCat.of Y := SteinFactor.δ f.base

abbrev sheaf (f : X ⟶ Y) : TopCat.Sheaf RingCat.{0} (TopCat.of (middle f)) := Evaluated.direct (Y := middle f) X.R (projection f)

abbrev constants (f : X ⟶ Y) : ℂ →+* Coeff (sheaf f) ⊤ := X.scalars

abbrev values (f : X ⟶ Y) (h : IsProperMap f.base) : Evaluated (sheaf f) :=
  Evaluated.image X.T (SteinFactor.descent X.atlas Y.atlas f.hol h)

theorem first_values (f : X ⟶ Y) (h : IsProperMap f.base) :
    Evaluated.Values (f := projection f) X.evaluations (values f h) (𝟙 (sheaf f)) :=
  Evaluated.image_values X.T (SteinFactor.descent X.atlas Y.atlas f.hol h)

theorem last_values (f : X ⟶ Y) (h : IsProperMap f.base) :
    Evaluated.Values (f := base f) (values f h) Y.evaluations f.lift.σ :=
  Evaluated.descended X.T (SteinFactor.descent X.atlas Y.atlas f.hol h)
    (k := base f) (u := f.lift.σ) f.values

theorem finite (f : X ⟶ Y) (h : IsProperMap f.base) : FiniteOver (base f) :=
  SteinFactor.finite_out X.atlas Y.atlas f.hol h

theorem hausdorff (f : X ⟶ Y) (h : IsProperMap f.base) : T2Space (middle f) :=
  SteinFactor.hausdorff X.atlas Y.atlas f.hol h

theorem compact_neighbourhoods (f : X ⟶ Y) (h : IsProperMap f.base) :
    LocallyCompactSpace (middle f) :=
  SteinFactor.locally_compact X.atlas Y.atlas f.hol h

theorem countable (f : X ⟶ Y) (h : IsProperMap f.base) : SecondCountableTopology (middle f) :=
  SteinFactor.second_countable X.atlas Y.atlas f.hol h

def Generates (f : X ⟶ Y) (V : Opens Y) (s : I → Coeff X.R (pre f.base V)) : Prop :=
  Evaluated.Expansion (f := base f) (R := sheaf f) f.lift.σ V s

theorem Piece.identify (M : Piece f V s) (h : IsProperMap f.base) (g : Generates f V s) :
    ∃ j : TopCat.of M.K ⟶ TopCat.of (middle f), Topology.IsOpenEmbedding j ∧
      M.q.base ≫ j = M.a.base ≫ projection f ∧
      ∀ z, projection f z ∈ range j → z ∈ range M.a.base := by
  let _ := hausdorff f h
  exact Evaluated.Expansion.identify g (last_values f h) (first_values f h)
    (finite f h) (SteinFactor.quotient f.base) M.quotient M.embedding M.image
    (fun x => M.lands (show x ∈ (⊤ : Opens M.L) from trivial)) M.test
end SteinModel
end Oka.Grauert.AnalyticSpace
