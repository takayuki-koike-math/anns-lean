module

public import Oka.SquareTraceZero

/-! Compatibility of proper base change on supports with derived exchange, proved by dimension shifting. -/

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

theorem comparison (q : ℕ) (x : source σ c (k p) M q) :
    SupportTrace.equiv τ c' p N hg q (onStalk sq v d d' c c' p q x) =
      fibre sq v p q (SupportTrace.equiv σ c (k p) M hf q x) := by
  induction q generalizing M N with
  | zero => exact at_zero sq v d d' c c' p hf hg x
  | succ q ih =>
    obtain ⟨y,rfl⟩ := Godement.shift_onto σ c (k p) M d q x
    rw [stalk_step,
      SupportTrace.boundary_formula τ c' p (Godement.row_exact d' N) (Godement.proper_middle d' hg),
      SupportTrace.boundary_formula σ c (k p) (Godement.row_exact d M) (Godement.proper_middle d hf),
      ih,fibre_step]

include hf hg in
theorem stalk_independent (l : ℂ →+* Coeff R ⊤) (l' : ℂ →+* Coeff R' ⊤) (q : ℕ)
    (x : source σ c (k p) M q) :
    onStalk sq v d d' c c' p q x = onStalk sq v l l' c c' p q x := by
  apply (SupportTrace.equiv τ c' p N hg q).injective
  rw [comparison sq v d d' c c' p hf hg,comparison sq v l l' c c' p hf hg]
end Oka.Grauert.BaseSquare
