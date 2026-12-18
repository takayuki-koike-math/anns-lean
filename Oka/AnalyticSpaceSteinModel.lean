module

public import Oka.AnalyticSpaceSteinGraph
public import Oka.AnalyticSpaceOpenSpace
public import Oka.EvaluatedSquare

/-! Local analytic models of the quotient obtained from the proper image over each open set of the base. -/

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

open OpenPart
variable {V : Opens Y}

structure Piece (f : X ⟶ Y) (V : Opens Y) (s : I → Coeff X.R (pre f.base V)) where
  L : AnalyticSpace
  K : AnalyticSpace
  a : L ⟶ X
  q : L ⟶ K
  l : K ⟶ Y
  triangle : q ≫ l = a ≫ f
  embedding : Topology.IsOpenEmbedding a.base
  image : Set.range a.base = (pre f.base V : Set X)
  chart : ∀ U : Opens X, (U : Set X) ⊆ Set.range a.base → Function.Bijective (pull a.lift.σ U)
  quotient : Topology.IsQuotientMap q.base
  detects : ∀ U, Function.Injective (pull q.lift.σ U)
  lands : ⊤ ≤ pre a.base (pre f.base V)
  contains : ∀ i, ∃ t, pull q.lift.σ ⊤ t =
    ρ L.R lands (pull a.lift.σ (pre f.base V) (s i))
  test : ∀ x y, q.base x = q.base y ↔ f.base (a.base x) = f.base (a.base y) ∧
    ∀ i, X.evaluations.ev ⟨a.base x,lands (show x ∈ (⊤ : Opens L) from trivial)⟩ (s i) =
      X.evaluations.ev ⟨a.base y,lands (show y ∈ (⊤ : Opens L) from trivial)⟩ (s i)

theorem open_sections (U P : Opens X) (d : (P : Set X) ⊆ Set.range (inclusion U).base) :
    Function.Bijective (pull (inclusion U).lift.σ P) := by
  rw [OpenPart.range] at d
  exact Evaluated.bijective_res (R := X.R) (Stein.Open.cut U P)
    (Stein.Open.up_down U (show P ≤ U from d)).ge

theorem on_domain (f : X ⟶ Y) (h : IsProperMap f.base)
    (V : Opens Y) (s : I → Coeff X.R (pre f.base V)) : Nonempty (Piece f V s) := by
  let U := pre f.base V
  let L := space U
  let a := inclusion U
  have w : (⊤ : Opens L) ≤ pre a.base U := fun x _ => x.property
  let t : I → Coeff L.R ⊤ := fun i => ρ L.R w (pull a.lift.σ U (s i))
  let r : L ⟶ space V := lift V (a ≫ f) (fun x => x.property)
  have p : r.base = Locality.part f.base V := by
    ext1 x
    exact lift_base V (a ≫ f) (fun z => z.property) x
  have hr : IsProperMap r.base := by rw [p]; exact Locality.sub_proper h V
  obtain ⟨K,q,l,b,hq,d,u,e⟩ := graph r hr t
  have m : q ≫ l ≫ inclusion V = a ≫ f := by
    rw [← Category.assoc,b]
    exact lift_comp _ _ _
  refine ⟨⟨L,K,a,q,l ≫ inclusion V,m,(immersion U).embedding,OpenPart.range U,
    open_sections U,hq,d,w,u,?_⟩⟩
  have v (x : L) (i : I) : L.evaluations.ev ⟨x,trivial⟩ (t i) =
      X.evaluations.ev ⟨a.base x,x.property⟩ (s i) :=
    (L.evaluations.res w ⟨x,trivial⟩ _).trans (a.values U (s i) ⟨x,x.property⟩)
  intro x y
  rw [e,p]
  refine and_congr ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ ?_
  exact ⟨fun h i => (v x i).symm.trans ((h i).trans (v y i)),
    fun h i => (v x i).trans ((h i).trans (v y i).symm)⟩
end SteinModel
end Oka.Grauert.AnalyticSpace
