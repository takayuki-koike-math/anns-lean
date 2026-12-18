module

public import Oka.SquareClosedTransfer
public import Oka.TraceOverStalkNaturality

/-! Closed-fibre comparison from the ambient stalks. -/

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

/-- Fibre geometry and the map on closed coefficient stalks. No cohomology is used. -/
structure FibreMatch : Prop where
  embedding : Topology.IsClosedEmbedding (onFibre sq p)
  onto : Function.Surjective (onFibre sq p)
  stalks : ∀ z : Fiber g p, Function.Bijective
    (stalkMap η d d' z.val (closedMap u u' r sq v d d' p b'))

theorem of_compact [T2Space X] (e : IsCompact (Fiber g p))
    (t : Function.Bijective (onFibre sq p))
    (a : ∀ z : Fiber g p, Function.Bijective
      (stalkMap η d d' z.val (closedMap u u' r sq v d d' p b'))) :
    FibreMatch u u' r sq v d d' p b' := by
  let _ := isCompact_iff_compactSpace.mp e
  exact ⟨(onFibre sq p).hom.continuous.isClosedEmbedding t.1,t.2,a⟩

theorem of_proper [T2Space X] (hg : IsProperMap g)
    (t : Function.Bijective (onFibre sq p))
    (a : ∀ z : Fiber g p, Function.Bijective
      (stalkMap η d d' z.val (closedMap u u' r sq v d d' p b'))) :
    FibreMatch u u' r sq v d d' p b' :=
  of_compact u u' r sq v d d' p b' (ProperBase.of_proper p hg).compact t a

variable (m : FibreMatch u u' r sq v d d' p b')

include m in
theorem iso_of_match :
    IsIso (coefficients sq (closedMap u u' r sq v d d' p b') p) :=
  TraceOver.module_iso η d d' _ (sends sq p) m.embedding.isInducing m.onto m.stalks

include m in
theorem bijective_of_match [T2Space X'] (q : ℕ) :
    Function.Bijective (onClosed u u' r sq v d d' p b' q) :=
  closed_bijective u u' r sq v d d' p b' m.embedding m.onto
    (iso_of_match u u' r sq v d d' p b' m) q

include m in
theorem good_of_match [T2Space X'] (q : ℕ) (a : TraceChange.Good u q (k p) d M) :
    TraceChange.Good u' q p d' N :=
  good u u' r sq v d d' p b' q (bijective_of_match u u' r sq v d d' p b' m q).2 a
end Oka.Grauert.BaseSquare
