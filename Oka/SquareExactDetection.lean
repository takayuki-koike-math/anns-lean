module

public import Oka.SquareTraceIndependent

/-! An equality of sheaf maps over a continuous map may be verified on its semilinear stalk maps. -/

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

variable {P P₁ : SheafOfModules.{0} S} {Q Q₁ : SheafOfModules.{0} S'}
variable (u : P ⟶ push κ Q) (a : P ⟶ P₁) (b : Q ⟶ Q₁) (w : P₁ ⟶ push κ Q₁)

theorem after (x : G c P (k p)) :
    Ringed.stalkMap κ c c' p (a ≫ w) x =
      Ringed.stalkMap κ c c' p w (morph c (k p) a x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show k p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,Ringed.on_germ,Ringed.on_germ]
  rfl

theorem before (x : G c P (k p)) :
    Ringed.stalkMap κ c c' p (u ≫ (direct κ).map b) x =
      morph c' p b (Ringed.stalkMap κ c c' p u x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show k p ∈ (⊤ : Opens Y) from trivial)
  rw [Ringed.on_germ,Ringed.on_germ,morph_germ]
  rfl

theorem commutes_iff :
    a ≫ w = u ≫ (direct κ).map b ↔
      ∀ (y : Y') (x : G c P (k y)),
        Ringed.stalkMap κ c c' y w (morph c (k y) a x) =
          morph c' y b (Ringed.stalkMap κ c c' y u x) := by
  refine ⟨fun e y x => Ringed.natural κ c c' y u a b w e x,fun e => ?_⟩
  apply by_stalk c c'
  intro y x
  rw [after,before,e]
end Oka.Grauert.BaseSquare
