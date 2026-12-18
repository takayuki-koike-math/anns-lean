module

public import Oka.AnalyticSpaceSteinCharts
public import Oka.AnalyticSpaceSteinUniversal

/-! Stein factorization for every proper morphism of the analytic category. The middle space has the full direct-image sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

namespace SteinModel
variable (f : X ⟶ Y) (h : IsProperMap f.base)

def space : AnalyticSpace :=
  let _ := hausdorff f h
  let _ := compact_neighbourhoods f h
  let _ := countable f h
  (cover f h).space

def first : X ⟶ space f h :=
  ofValues (projection f) (𝟙 (sheaf f)) (fun P s x => first_values f h P s x) (fun _ => rfl)

def last : space f h ⟶ Y :=
  ofValues (base f) f.lift.σ (fun P s x => last_values f h P s x) f.constants

theorem composite : first f h ≫ last f h = f :=
  Hom.section_ext (fun _ => rfl) fun _ _ _ => (ρ_id _).symm

theorem is_projection : SteinProjection (first f h) where
  proper := SteinFactor.proper_point X.atlas Y.atlas f.hol h
  structure_iso := inferInstanceAs (IsIso (𝟙 (sheaf f)))

theorem factorization : IsSteinFactorization f (first f h) (last f h) :=
  ⟨composite f h,is_projection f h,SteinFactor.proper_out h,finite f h⟩

theorem points (x : X) : (first f h).base x = SteinFactor.point f.base x := rfl

theorem sheaf_sections (P : Opens (space f h)) (s : Coeff (space f h).R P) :
    pull (first f h).lift.σ P s = (show Coeff X.R (pre (projection f) P) from s) := rfl

end SteinModel

/-- There is no assumption on the dimension of the fibres or the reducedness of the spaces. -/
theorem stein_factorization (f : X ⟶ Y) (h : IsProperMap f.base) :
    ∃ (T : AnalyticSpace) (q : X ⟶ T) (k : T ⟶ Y), IsSteinFactorization f q k :=
  ⟨_,_,_,SteinModel.factorization f h⟩
end Oka.Grauert.AnalyticSpace
