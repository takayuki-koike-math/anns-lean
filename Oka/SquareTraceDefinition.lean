module

public import Oka.TraceOverModules
public import Oka.SupportBoundaryNatural

/-! Actual pullback of trace cohomology on the geometric fibres of a commutative square. -/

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

include sq in
theorem sends : Set.MapsTo h (Fiber g p) (Fiber f (k p)) := by
  intro z hz
  change f (h z) = k p
  rw [sq.square,show g z = p from hz]

abbrev onFibre : TopCat.of (Fiber g p) ⟶ TopCat.of (Fiber f (k p)) :=
  TraceOver.cut h (sends sq p)

abbrev coefficients : trace f (k p) M ⟶
    (directAb (onFibre sq p)).obj (trace g p N) :=
  TraceOver.move h (TraceOver.forget η v) (sends sq p)

abbrev fibre (q : ℕ) : target f (k p) M q →+ target g p N q :=
  AbOver.map (onFibre sq p) (coefficients sq v p) q

theorem fibre_natural (q : ℕ) (a : M ⟶ M₁) (b : N ⟶ N₁) (w : M₁ ⟶ push η N₁)
    (e : a ≫ w = v ≫ (direct η).map b) (x : target f (k p) M q) :
    fibre sq w p q (rightMap f (k p) a q x) =
      rightMap g p b q (fibre sq v p q x) :=
  TraceOver.map_natural h _ (sends sq p) q _ _ _ (TraceOver.forget_natural η v a b w e) x

theorem fibre_step (q : ℕ) (x : target f (k p) (Godement.row d M).X₃ q) :
    fibre sq v p (q+1) (fibreBoundary f (k p) (Godement.row_exact d M) q x) =
      fibreBoundary g p (Godement.row_exact d' N) q
        (fibre sq (Ringed.quotient η d d' v) p q x) :=
  TraceOver.module_delta η (sends sq p) (Ringed.row η d d' v)
    (Godement.row_exact d M) (Godement.row_exact d' N) q x
end Oka.Grauert.BaseSquare
