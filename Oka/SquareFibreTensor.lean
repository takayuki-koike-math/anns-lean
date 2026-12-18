module

public import Oka.SquareFibreModulo
public import Oka.IdealOverTensor

/-! Analytic fibre rings and the pullback criterion on coefficient modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower Ringed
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

/-- Comparison of the local rings of the analytic fibres, retaining their nilpotents. -/
def fibreRings (z : Fiber g p) :=
  IdealOver.quotients η z.val T' T (maps_pulled u u' sq (maps_point r p))

/-- The two local tests on the spaces above the given point. -/
structure TensorMatch : Prop where
  rings : ∀ z : Fiber g p, Function.Bijective (fibreRings u u' r sq p z)
  modules : ∀ z : Fiber g p, Function.Bijective (IdealOver.tensor η d d' z.val v T' T)

variable (j : TensorMatch u u' r sq v d d' p)

omit [T2Space Y'] in
include j in
theorem modulo_of_tensor : MatchesModulo (k := k) u u' v d d' p :=
  fun z => IdealOver.modulo_of_tensor η d d' z.val v T' T
    (maps_pulled u u' sq (maps_point r p)) (j.rings z) (j.modules z)

variable [T2Space Y] (b : Atlas B)

include j b in
theorem match_of_tensor (t : Topology.IsClosedEmbedding (onFibre sq p))
    (s : Function.Surjective (onFibre sq p)) :
    FibreMatch u u' r sq v d d' p b' :=
  match_of_modulo u u' r sq v d d' p b' b t s (modulo_of_tensor u u' r sq v d d' p j)

include j b in
theorem tensor_proper [T2Space X] (hg : IsProperMap g)
    (t : Function.Bijective (onFibre sq p)) :
    FibreMatch u u' r sq v d d' p b' :=
  match_of_proper u u' r sq v d d' p b' b hg t (modulo_of_tensor u u' r sq v d d' p j)
end Oka.Grauert.BaseSquare
