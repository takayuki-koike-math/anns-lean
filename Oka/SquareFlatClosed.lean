module

public import Oka.SquareFlatAlong
public import Oka.BaseTensorResidue

/-! The first-order quotient of the ring test identifies the coefficient stalks on the closed fibres. -/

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
variable (b : Atlas B)

include b in
theorem quotient_test :
    let _ := ring D (k p)
    let _ := ring D' p
    ChangeScalars.QuotientTest (Ringed.scalar r.σ p) (maximal D (k p)) (maximal D' p) := by
  let _ := ring D (k p)
  let _ := ring D' p
  refine ⟨residue_onto r p b, fun a ha => ?_⟩
  change RegularSequence.pullAt r p a ∈ maximal D' p at ha
  rw [mem_maximal,eval_pullAt] at ha
  exact ha

variable [T2Space Y] [T2Space Y'] (b' : Atlas B')

include b in
theorem closed_of_jets (l : JetTest u u' r sq p z)
    (t : Function.Bijective (IdealOver.tensor η d d' z.val v T' T)) :
    Function.Bijective (Ringed.stalkMap η d d' z.val (closedMap u u' r sq v d d' p b')) := by
  let _ := ring D (k p)
  let _ := ring D' p
  have j : Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z)
      (StalkRing.stalk S' p ⧸ maximal D' p)) := by
    have i : Function.Bijective (BaseTensor.compare (pointMap u u' r sq v d d' p z)
        (StalkRing.stalk S' p ⧸ maximal D' p ^ 1)) :=
      moduleTest u u' r sq v d d' p z _ (l 1) t
    rw [pow_one] at i
    exact i
  exact BaseTensor.residue_square (pointMap u u' r sq v d d' p z)
    (maximal D (k p)) (maximal D' p) (quotient_test r p b) j
    (TraceTensor.project u (k p) d (onFibre sq p z) (toClosed u d {k p} M))
    (TraceTensor.project u' p d' z (toClosed u' d' {p} N))
    (pointMap u u' r sq (closedMap u u' r sq v d d' p b') d d' p z)
    (fun y => (point_natural u u' r sq v d d' p z _ _ _
      (closed_comm u u' r sq v d d' p b') y).symm)
    (project_onto u (k p) d (onFibre sq p z) (toClosed u d {k p} M))
    (project_onto u' p d' z (toClosed u' d' {p} N))
    (maximal_kernel u (k p) d (onFibre sq p z) b M)
    (maximal_kernel u' p d' z b' N)
end Oka.Grauert.BaseSquare
