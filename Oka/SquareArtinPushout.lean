module

public import Oka.SquareArtinIff
public import Oka.ArtinSquareEquations

/-! Pointwise quotient and pushout criteria on a square of ringed spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.BaseSquare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase IdealFamily TraceTower RegularSequence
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

/-- Algebraic pushout of the stalks. Sufficient even without a finiteness hypothesis. -/
def RingPushout : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  ArtinSquare.Universal (Ringed.scalar r.σ p) (Ringed.scalar η z.val)

/-- The two horizontal homomorphisms are quotient maps, and the same equations cut out both. -/
def QuotientRings : Prop :=
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  ArtinSquare.Closed (Ringed.scalar r.σ p) (Ringed.scalar η z.val)

theorem pushout_of_quotient (t : QuotientRings u u' r sq p z) :
    RingPushout u u' r sq p z := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  exact ArtinSquare.universal_closed (Ringed.scalar η z.val) (ringArrow u u' r sq p z)
    (fun _ => rfl) t

theorem quotient_iff (s : Function.Surjective (Ringed.scalar r.σ p)) :
    QuotientRings u u' r sq p z ↔ RingPushout u u' r sq p z := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  exact ArtinSquare.closed_iff (Ringed.scalar η z.val) (ringArrow u u' r sq p z)
    (fun _ => rfl) s

theorem ring_test_of_pushout (t : RingPushout u u' r sq p z)
    (E : ModuleCat.{0} (stalk S' p)) : RingTest u u' r sq p z E := by
  let _ := ring D (k p)
  let _ := ring D' p
  let _ := ring T (h z.val)
  let _ := ring T' z.val
  let _ := (show StalkRing.stalk S (k p) →+* StalkRing.stalk R (h z.val) from
      alongHom u.σ (k p) (onFibre sq p z)).toAlgebra
  let _ := (alongHom u'.σ p z).toAlgebra
  exact ArtinSquare.universal_tensors (Ringed.scalar η z.val) (ringArrow u u' r sq p z)
    (fun _ => rfl) t E

theorem jets_of_pushout (i : Function.Bijective (onFibre sq p))
    (t : ∀ z, RingPushout u u' r sq p z) : JetSquare u u' r sq p :=
  ⟨i,fun z _ => ring_test_of_pushout u u' r sq p z (t z) _⟩

theorem jets_of_quotient (i : Function.Bijective (onFibre sq p))
    (t : ∀ z, QuotientRings u u' r sq p z) : JetSquare u u' r sq p :=
  jets_of_pushout u u' r sq p i (fun z => pushout_of_quotient u u' r sq p z (t z))
end Oka.Grauert.BaseSquare
