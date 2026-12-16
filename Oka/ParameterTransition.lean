module

public import Oka.ParameterPower

/-! Functoriality of the canonical comparison in the coefficients and in the order of the infinitesimal neighbourhood. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Parameter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}


variable {s t w : Coeff R ⊤} (T) (a : M ⟶ N)

def reduce (e : s = w*t) : modBy T M s ⟶ modBy T N t :=
  cokernel.desc (times T M s) (a ≫ cokernel.π (times T N t)) (by
    rw [← Category.assoc,natural,e,times_mul,Category.assoc,Category.assoc,
      cokernel.condition,comp_zero,comp_zero])

@[reassoc (attr := simp)]
theorem π_reduce (e : s = w*t) :
    cokernel.π (times T M s) ≫ reduce T a e = a ≫ cokernel.π (times T N t) :=
  cokernel.π_desc _ _ _

theorem reduce_epi [Epi a] (e : s = w*t) : Epi (reduce T a e) := by
  have : Epi (cokernel.π (times T M s) ≫ reduce T a e) := by rw [π_reduce]; infer_instance
  exact epi_of_epi (cokernel.π (times T M s)) _

theorem reduce_comp {P : SheafOfModules.{0} R}
    {b : N ⟶ P} {r v : Coeff R ⊤} (e : s = w*t) (d : t = v*r) :
    reduce T a e ≫ reduce T b d =
      reduce T (a ≫ b) (show s = w*v*r by rw [e,d,mul_assoc]) := by
  rw [← cancel_epi (cokernel.π (times T M s)),π_reduce_assoc,π_reduce,π_reduce,
    Category.assoc]

variable {T} {z y r : Coeff S ⊤}

theorem pull_factor (e : z = r*y) :
    pull u.σ ⊤ z = pull u.σ ⊤ r * pull u.σ ⊤ y := by rw [e,map_mul]

theorem natural_comparison (e : z = r*y) (q : ℕ) :
    reduce D (((direct u.σ).rightDerived q).map a) e ≫ comparison u N y q =
      comparison u M z q ≫ ((direct u.σ).rightDerived q).map
        (reduce T a (pull_factor u e)) := by
  rw [← cancel_epi (cokernel.π (times D (image u M q) z)),π_reduce_assoc,
    π_comparison,π_comparison_assoc,res,res,← Functor.map_comp,
    ← Functor.map_comp,proj,proj,π_reduce]

end Oka.Grauert.Parameter
