module

public import Oka.AnalyticSpaceLinearRows

/-! Semilinear maps on the stalks vary analytically when the chosen generators have prescribed global values. -/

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

variable {a : ∀ x : T, ComplexStalk.G Y.scalars M (f.base x) →+ T.LocalRing x}
variable (d : ∀ x b u, a x (act b u) = f.stalkMap x b * a x u)
variable (k : Generates M s) (l : Lands f U)
variable (e : ∀ x i, a x (ComplexStalk.germ Y.scalars M (l x) (s i)) = global T.R x (z i))

include d k e in
theorem exists_value (v : Sec M V) :
    ∃! w : Coeff T.R (pre f.base V), ∀ x : pre f.base V,
      germ T.R x.property w = a x.val (ComplexStalk.germ Y.scalars M x.property v) := by
  apply GermFamily.glue
  intro x
  have hx : f.base x.val ∈ V ⊓ U := ⟨x.property,l _⟩
  obtain ⟨D,p,u,b,t⟩ := k.expand inf_le_right (rst M inf_le_left v) (f.base x.val) hx
  let W := pre f.base D
  let w : Coeff T.R W := ∑ i, pull f.lift.σ D (b i) * ρ T.R le_top (z i)
  refine ⟨W,pre_le f.base (p.trans inf_le_left),u,w,?_⟩
  intro y
  have q : f.base y.val ∈ D := y.property
  have m := congrArg (ComplexStalk.germ Y.scalars M q) t
  rw [rst_rst,ComplexStalk.at_res] at m
  change germ T.R y.property w =
    a y.val (ComplexStalk.germ Y.scalars M ((p.trans inf_le_left) q) v)
  rw [← m,ComplexStalk.at_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,StalkRing.restrict,← act_germ,d,ComplexStalk.at_res,e,
    pullAt_germ f.lift y.val q]

include d k e in
theorem realizes :
    ∃ m : M ⟶ Target f, ∀ (D : Opens Y) (v : Sec M D) (x : pre f.base D),
      germ T.R x.property (component f.lift m D v) =
        a x.val (ComplexStalk.germ Y.scalars M x.property v) := by
  choose b t using fun D (v : Sec M D) => (exists_value d k l e v).exists
  have add (D) (v w : Sec M D) : b D (v+w) = b D v + b D w := by
    apply GermFamily.germ_ext
    intro x
    rw [t,ComplexStalk.at_add,map_add,map_add,t,t]
  have mul (D) (r : Coeff Y.R D) (v : Sec M D) :
      b D (r • v) = pull f.lift.σ D r * b D v := by
    apply GermFamily.germ_ext
    intro x
    rw [t,← act_germ,d,map_mul,t,pullAt_germ]
  have res {P Q} (j : Q ≤ P) (v : Sec M P) :
      b Q (rst M j v) = ρ T.R (pre_le f.base j) (b P v) := by
    apply GermFamily.germ_ext
    intro x
    rw [t,ComplexStalk.at_res,StalkRing.restrict]
    exact (t P v ⟨x.val,j x.property⟩).symm
  exact ⟨ofSections f b add mul res,t⟩
end LinearSpace
end Oka.Grauert.AnalyticSpace
