module

public import Oka.AnalyticSpaceLinearDomain

/-! The linear equations for a local chart. Each solution induces a semilinear map on all stalks of the coefficient sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan SplitExtension StalkModule Stein.Thickening LocalRank


namespace LinearSpace
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {M : SheafOfModules.{0} Y.R} {N : SheafOfModules.{0} X.R}
variable {U V : Opens Y}
variable {I J : Type} [Fintype I] [Fintype J]
variable {s : I → Sec M U} {j : V ≤ U} {r : J → Row Y.R I V}
variable {f : T ⟶ Y} {z : I → Coeff T.R ⊤}

def equations (r : J → Row Y.R I V) (h : Lands f V) (z : I → Coeff T.R ⊤) :
    J → Coeff T.R ⊤ :=
  fun l => ∑ i, h.onBase (r l i) * z i

omit [Fintype J] in
theorem equations_natural (r : J → Row Y.R I V) (h : Lands f V)
    (z : I → Coeff T.R ⊤) (g : S ⟶ T) (l : J) :
    equations r (h.comp g) (fun i => pull g.lift.σ ⊤ (z i)) l =
      pull g.lift.σ ⊤ (equations r h z l) := by
  simp only [equations,map_sum,map_mul]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * pull g.lift.σ ⊤ (z i)) (h.onBase_natural g _)

theorem Form.satisfies (a : Form M T) (h : Lands a.over V) (t : Relators s j r) :
    equations r h (fun i => a.read (h.mono j) (s i)) = 0 := by
  ext l
  have e := congrArg (a.read h) (show ∑ i, r l i • rst M j (s i) = 0 from t.1 l)
  simp only [map_sum,read_scale,read_res,map_zero] at e
  exact e

theorem solution_on_stalk (k : Generates M s) (t : Relators s j r)
    (h : Lands f V) (e : equations r h z = 0) (x : T) :
    ∃ a : ComplexStalk.G Y.scalars M (f.base x) →+ T.LocalRing x,
      (∀ b u, a (act b u) = f.stalkMap x b * a u) ∧
      ∀ i, a (ComplexStalk.germ Y.scalars M (j (h x)) (s i)) = global T.R x (z i) := by
  let _ := structureAt Y.scalars M (f.base x)
  apply on_presentation (f.stalkMap x) (germs Y.scalars s (j (h x))) (rows r (h x))
    (germs_generate Y.scalars k _) (presentation Y.scalars t (h x)) (fun i => global T.R x (z i))
  intro l
  have d := congrArg (global T.R x) (congrFun e l)
  simp only [equations,map_sum,map_mul,Lands.onBase_germ,Pi.zero_apply,map_zero] at d
  exact d
end LinearSpace
end Oka.Grauert.AnalyticSpace
