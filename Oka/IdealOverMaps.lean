module

public import Oka.SquareTensorNatural
public import Oka.IdealFamilyDescent

/-! Transport a family of ideals and its multiples in module stalks across a ringed morphism. -/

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

def Maps (P : Ideals S) (Q : Ideals R) : Prop :=
  ∀ x : X, ∀ s ∈ P (f x), Ringed.scalar σ x s ∈ Q x

variable (h : Maps σ P Q)

include h in
theorem maps_part (z : G c M (f x)) (hz : z ∈ part c P M (f x)) :
    Ringed.stalkMap σ c d x v z ∈ part d Q N x := by
  let _ := structureAt c M (f x)
  let _ := structureAt d N x
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro s hs t _
    rw [(Ringed.stalkMap σ c d x v).map_smulₛₗ]
    exact Submodule.smul_mem_smul (h x s hs) Submodule.mem_top
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

theorem stalk_zero (z : G c M (f x)) :
    Ringed.stalkMap σ c d x (0 : M ⟶ push σ N) z = 0 := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr z (show f x ∈ (⊤ : Opens Y) from trivial)
  rw [Ringed.on_germ]
  exact at_zero d (M := N) (show x ∈ pre f U from hu)
end Oka.Grauert.IdealOver
