module

public import Oka.SquareExactBoundary
public import Oka.TraceTowerModule
public import Oka.TraceGermLinear

/-! Semilinearity for the intrinsic two local-ring actions on actual fibre cohomology. -/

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

variable [T2Space X] [T2Space X'] (hf : ProperSupport f M) (hg : ProperSupport g N)
variable (q : ℕ)
open TraceTower

include d d' c c' hf hg in
theorem fibre_smul (z : StalkRing.stalk S (k p)) (x : target f (k p) M q) :
    let _ := TraceGerm.moduleAt σ (k p) M q
    let _ := TraceGerm.moduleAt τ p N q
    fibre sq v p q (z • x) = Ringed.scalar κ p z • fibre sq v p q x := by
  let _ := TraceGerm.moduleAt σ (k p) M q
  let _ := TraceGerm.moduleAt τ p N q
  obtain ⟨y,rfl⟩ := (SupportTrace.equiv σ c (k p) M hf q).surjective x
  let t := SupportTrace.equiv σ c (k p) M hf q
  let s := SupportTrace.equiv τ c' p N hg q
  have e (w : source σ c (k p) M q) :
      fibre sq v p q (t w) = s (onStalk sq v d d' c c' p q w) :=
    (comparison sq v d d' c c' p hf hg q w).symm
  exact (congrArg (fibre sq v p q) (TraceGerm.equiv_smul σ c (k p) M hf q z y).symm).trans
    ((e (act z y)).trans
      ((congrArg s (Ringed.on_act κ c c' p (derived sq v d d' q) z y)).trans
        ((TraceGerm.equiv_smul τ c' p N hg q _ _).trans
          (congrArg (fun w : target g p N q => Ringed.scalar κ p z • w) (e y).symm))))

def semilinear : H σ (k p) M q →ₛₗ[Ringed.scalar κ p] H τ p N q where
  toFun := fibre sq v p q
  map_add' x y := map_add (fibre sq v p q) x y
  map_smul' z x := fibre_smul sq v d d' c c' p hf hg q z x

theorem semilinear_apply (x : H σ (k p) M q) :
    semilinear sq v d d' c c' p hf hg q x = fibre sq v p q x := rfl
end Oka.Grauert.BaseSquare
