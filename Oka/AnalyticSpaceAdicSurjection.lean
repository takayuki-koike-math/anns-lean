module

public import Oka.AnalyticSpaceAdicEstimate

/-! One sufficiently high infinitesimal neighbourhood at a point detects generation of every higher direct image there. The bound is uniform in the degree and the generating family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily ProperBase


namespace BaseChange
variable {X Y : AnalyticSpace} {f : X ⟶ Y} {M : SheafOfModules.{0} X.R}
variable (h : ProperSupport f.base M) (m : Coherent X.R M) (y : Y)
variable {P : SheafOfModules.{0} Y.R} {q : ℕ} (v : P ⟶ (image f q).obj M)

variable {W Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {k : Z ⟶ Y}

def changeOf (sq : IsPullback j g f k) :
    (pull k).obj P ⟶ (image g q).obj ((pull j).obj M) :=
  (pull k).map v ≫ change sq q M

theorem specializeOf (r : ℕ) (x : G Y.scalars P y) :
    specializeThick y r q f M (morph Y.scalars y v x) =
    morph (thickPoint y r).space.scalars (centre y r)
      (changeOf v ((thickPoint y r).isPullback f)) (truncate y r P x) := by
  rw [changeOf,ComplexStalk.comp]
  exact congrArg (morph (thickPoint y r).space.scalars (centre y r)
    (change ((thickPoint y r).isPullback f) q M))
      (unitLinear_natural v (thickPoint y r).inclusion (centre y r) x)

include h m in
theorem generators_order :
    ∃ n : ℕ, ∀ r ≥ n, ∀ {q : ℕ} {P : SheafOfModules.{0} Y.R}
      (v : P ⟶ (image f q).obj M), Epi (changeOf v ((thickPoint y r).isPullback f)) →
        Function.Surjective (morph Y.scalars y v) := by
  obtain ⟨n,_,e⟩ := thick_order h m y 1
  refine ⟨n,fun r a q P v t => ?_⟩
  let _ := ring Y.T y
  let _ := structureAt Y.scalars P y
  let _ := structureAt Y.scalars ((image f q).obj M) y
  let l : G Y.scalars P y →ₗ[Y.LocalRing y] G Y.scalars ((image f q).obj M) y :=
    { toFun := morph Y.scalars y v
      map_add' := map_add _
      map_smul' := act_natural Y.scalars y v }
  change Function.Surjective l
  apply LinearMap.range_eq_top.mp
  apply StalkModule.generators Y.scalars ((image f q).obj M) y Y.T Y.atlas
    (on_support f h m q).1 _ (maximal Y.T y) le_rfl
  intro x _
  obtain ⟨u,hu⟩ := ComplexStalk.onto (thickPoint y r).space.scalars (centre y r)
    (changeOf v ((thickPoint y r).isPullback f)) (specializeThick y r q f M x)
  obtain ⟨b,rfl⟩ := truncate_onto y r P u
  refine Submodule.mem_sup.mpr ⟨l b,⟨b,rfl⟩,x-l b,?_,add_sub_cancel _ _⟩
  have z : specializeThick y r q f M (x-l b) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr ((specializeOf y v r b).trans hu).symm)
  have k := e r a q (x-l b) z
  rw [FormalLifts.InPower,pow_one] at k
  exact k

include h m in
theorem epi_of_thick
    (a : ∀ y : Y, ∀ n, ∃ r ≥ n, Epi (changeOf v ((thickPoint y r).isPullback f))) : Epi v := by
  apply (FormalLifts.stalk_epi Y.scalars v).mpr
  intro p
  obtain ⟨n,b⟩ := generators_order h m p
  obtain ⟨r,e,t⟩ := a p n
  exact b r e v t
end BaseChange
end Oka.Grauert.AnalyticSpace
