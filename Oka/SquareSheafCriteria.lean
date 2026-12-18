module

public import Oka.SquareSheafDefinition
public import Oka.SquareTraceComparison

/-! Tensor tests and independence of auxiliary complex actions for the whole sheaf morphism. -/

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
variable {B : Functions Y} {B' : Functions Y'} (D : Thickening S B) (D' : Thickening S' B')
variable (q : ℕ)
open StalkRing TraceTower
open scoped TensorProduct

theorem sheafChange_bijective :
    Function.Bijective (morph c' p (sheafChange sq v d d' q)) ↔
      Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  Ringed.adjoint_bijective κ c c' p (derived sq v d d' q) D' D

theorem sheafChange_iso :
    IsIso (sheafChange sq v d d' q) ↔
      ∀ p, Function.Bijective (baseChange sq v d d' c c' p D D' q) :=
  Ringed.adjoint_iso κ c c' (derived sq v d d' q) D' D

theorem sheafChange_epi :
    Epi (sheafChange sq v d d' q) ↔
      ∀ p, Function.Surjective (baseChange sq v d d' c c' p D D' q) :=
  Ringed.adjoint_epi κ c c' (derived sq v d d' q) D' D

theorem sheafChange_mono :
    Mono (sheafChange sq v d d' q) ↔
      ∀ p, Function.Injective (baseChange sq v d d' c c' p D D' q) :=
  Ringed.adjoint_mono κ c c' (derived sq v d d' q) D' D

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)

include hf hg c c' in
theorem derived_independent (l : ℂ →+* Coeff R ⊤) (l' : ℂ →+* Coeff R' ⊤) :
    derived sq v d d' q = derived sq v l l' q :=
  Ringed.stalk_ext κ c c' _ _ (fun p => stalk_independent sq v d d' c c' p hf hg l l' q)

include hf hg c c' in
theorem sheafChange_independent (l : ℂ →+* Coeff R ⊤) (l' : ℂ →+* Coeff R' ⊤) :
    sheafChange sq v d d' q = sheafChange sq v l l' q := by
  unfold sheafChange
  rw [derived_independent sq v d d' c c' q hf hg l l']
end Oka.Grauert.BaseSquare
