module

public import Oka.IdealOverMaps

/-! Descend a coefficient morphism through a quotient on a different ringed space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealOver
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule IdealFamily JetInterpolation
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable (σ : Ringed.Arrow R S f)
variable (c : ℂ →+* Coeff S ⊤) (d : ℂ →+* Coeff R ⊤) (x : X)
variable {M M' : SheafOfModules.{0} S} {N N' : SheafOfModules.{0} R}
variable (v : M ⟶ push σ N)
variable {P P₁ : Ideals S} {Q Q₁ : Ideals R}

variable (h : Maps σ P Q) (b : N ⟶ N') (k : Kills d Q b)
include h k

theorem condition :
    incl c P M ≫ v ≫ (direct σ).map b = 0 := by
  apply BaseSquare.by_stalk c d
  intro y z
  rw [BaseSquare.after,BaseSquare.before,stalk_zero]
  exact k y _ (maps_part σ c d y v h _ (into_condition c (part c P M) z))

def descend : quotient c P M ⟶ push σ N' :=
  cokernel.desc (incl c P M) (v ≫ (direct σ).map b) (condition σ c d v h b k)

@[reassoc]
theorem comm :
    proj c P M ≫ descend σ c d v h b k = v ≫ (direct σ).map b :=
  cokernel.π_desc _ _ _

theorem unique (w : quotient c P M ⟶ push σ N')
    (e : proj c P M ≫ w = v ≫ (direct σ).map b) :
    w = descend σ c d v h b k := by
  rw [← cancel_epi (proj c P M),e,comm]

theorem stalk (z : G c M (f x)) :
    Ringed.stalkMap σ c d x (descend σ c d v h b k) (morph c (f x) (proj c P M) z) =
      morph d x b (Ringed.stalkMap σ c d x v z) :=
  Ringed.natural σ c d x v _ _ _ (comm σ c d v h b k) z
end Oka.Grauert.IdealOver
