module

public import Oka.SquareFreeStalk
public import Mathlib.RingTheory.LocalRing.Module

/-! On a topological pullback the fibre map is a homeomorphism. Finite flat base stalks are exactly finite free ones. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence StalkRing ClosedSupport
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
variable (z : Fiber g p)
open TraceTensor StalkRing
open scoped TensorProduct

theorem cartesian_embedding (t : Cartesian sq) : Topology.IsClosedEmbedding (onFibre sq p) := by
  refine ⟨?_,?_⟩
  · let l : Fiber f (k p) → X × Y' := fun x => (x.val,p)
    have e : l ∘ onFibre sq p = (fun z : X' => (h z,g z)) ∘
        (Subtype.val : Fiber g p → X') := by
      funext x
      exact Prod.ext rfl (show g x.val = p from x.property).symm
    apply Topology.IsEmbedding.of_comp (g := l) (onFibre sq p).hom.continuous
      (continuous_subtypeVal.prodMk continuous_const)
    rw [e]
    exact t.graph.comp Topology.IsEmbedding.subtypeVal
  · rw [Set.range_eq_univ.mpr (cartesian_bijective sq p t).2]
    exact isClosed_univ

def FiniteFlatAt : Prop :=
  let _ := ring D (k p)
  Module.Finite (stalk S (k p)) (baseModule r p) ∧
  Module.Flat (stalk S (k p)) (baseModule r p)

theorem finite_flat_iff (b : Atlas B) : FiniteFlatAt r p ↔ FiniteFreeAt r p := by
  let _ := ring D (k p)
  let _ := StalkRing.isLocal D b (k p)
  constructor
  · rintro ⟨f,g⟩
    exact ⟨f,Module.free_of_flat_of_isLocalRing⟩
  · rintro ⟨f,g⟩
    exact ⟨f,Module.Flat.of_free⟩
end Oka.Grauert.BaseSquare
