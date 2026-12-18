module

public import Oka.SquareTraceComparison
public import Oka.RestrictionGlue

/-! Stalkwise detection of equality and independence of scalar choices for proper supports. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {σ : Ringed.Arrow R S f} {τ : Ringed.Arrow R' S' g}
variable {η : Ringed.Arrow R' R h} {κ : Ringed.Arrow S' S k}
variable (sq : Commutes σ τ η κ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')

include c c' in
theorem by_stalk {P : SheafOfModules.{0} S} {Q : SheafOfModules.{0} S'}
    {u w : P ⟶ push κ Q}
    (e : ∀ (y : Y') (x : G c P (k y)),
      Ringed.stalkMap κ c c' y u x = Ringed.stalkMap κ c c' y w x) : u = w := by
  ext U s
  change action u U.unop s = action w U.unop s
  apply (upstairs κ Q U.unop).injective
  apply Restriction.germ_ext c'
  intro y
  have r := e y.val (germ c P (show k y.val ∈ U.unop from y.property) s)
  rw [Ringed.on_germ,Ringed.on_germ] at r
  exact r

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

include c c' hf hg in
theorem independent (l : ℂ →+* Coeff R ⊤) (l' : ℂ →+* Coeff R' ⊤) (q : ℕ) :
    derived sq v d d' q = derived sq v l l' q :=
  by_stalk c c' fun y x =>
    stalk_independent sq v d d' c c' y hf hg l l' q x
end Oka.Grauert.BaseSquare
