module

public import Oka.SquareQuotientEpi
public import Oka.SquareFibreMatch

/-! When the new specialization and the coefficient comparison on the closed fibre are bijective, old specialization tests the trace map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y}
variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
variable {R' : TopCat.Sheaf RingCat.{0} (TopCat.of X')}
variable {S' : TopCat.Sheaf RingCat.{0} (TopCat.of Y')}
variable {g : TopCat.of X' ⟶ TopCat.of Y'}
variable {h : TopCat.of X' ⟶ TopCat.of X} {k : TopCat.of Y' ⟶ TopCat.of Y}
variable {A : Functions X} {A' : Functions X'} {B : Functions Y} {B' : Functions Y'}
variable {T : Thickening R A} {D : Thickening S B} {T' : Thickening R' A'} {D' : Thickening S' B'}
variable {F : Grauert.Map A B f} {F' : Grauert.Map A' B' g}
variable (u : Layers.Lift T D F) (u' : Layers.Lift T' D' F')
variable {η : Ringed.Arrow R' R h}
variable {K : Grauert.Map B' B k} (r : Layers.Lift D' D K)
variable (sq : BaseSquare.Commutes u.σ u'.σ η r.σ)
variable {M M₁ M₂ : SheafOfModules.{0} R}
variable {N N₁ N₂ : SheafOfModules.{0} R'}
variable (v : M ⟶ push η N)
variable (d : ℂ →+* Coeff R ⊤) (d' : ℂ →+* Coeff R' ⊤)
variable {n : ℕ}
variable (c : ℂ →+* Coeff S ⊤) (c' : ℂ →+* Coeff S' ⊤) (p : Y')
variable {P P₁ : Ideals S} {Q Q₁ : Ideals S'}

variable [T2Space Y'] (b' : Atlas B')

variable [T2Space X'] (m : FibreMatch u u' r sq v d d' p b') (q : ℕ)
variable (e : Function.Bijective (TraceChange.specialize u' q p d' N))

include m e

theorem fibre_onto_good :
    Function.Surjective (fibre sq v p q) ↔ TraceChange.Good u q (k p) d M := by
  have a := bijective_of_match u u' r sq v d d' p b' m q
  constructor
  · intro h y
    obtain ⟨z,w⟩ := e.2 (onClosed u u' r sq v d d' p b' q y)
    obtain ⟨x,rfl⟩ := h z
    exact ⟨x,a.1 ((specialize u u' r sq v d d' p b' q x).trans w)⟩
  intro h z
  obtain ⟨y,t⟩ := a.2 (TraceChange.specialize u' q p d' N z)
  obtain ⟨x,rfl⟩ := h y
  exact ⟨x,e.1 ((specialize u u' r sq v d d' p b' q x).symm.trans t)⟩
end Oka.Grauert.BaseSquare
