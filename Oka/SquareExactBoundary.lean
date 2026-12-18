module

public import Oka.SquareExactDetection

/-! All connecting arrows are compatible with derived exchange for morphisms proper on coefficient supports. -/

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
variable {C : ShortComplex (SheafOfModules.{0} R)} {D : ShortComplex (SheafOfModules.{0} R')}
variable (w : C ⟶ D.map (direct η)) (e : C.ShortExact) (e' : D.ShortExact)
variable [T2Space X] [T2Space X'] (hf : ProperSupport f C.X₂) (hg : ProperSupport g D.X₂)

omit [T2Space X] [T2Space X'] in
theorem fibre_delta (q : ℕ) (x : target f (k p) C.X₃ q) :
    fibre sq w.τ₁ p (q+1) (fibreBoundary f (k p) e q x) =
      fibreBoundary g p e' q (fibre sq w.τ₃ p q x) :=
  TraceOver.module_delta η (sends sq p) w e e' q x

include hf hg in
theorem stalk_delta (q : ℕ) (x : source σ c (k p) C.X₃ q) :
    onStalk sq w.τ₁ d d' c c' p (q+1) (boundary σ c (k p) e q x) =
      boundary τ c' p e' q (onStalk sq w.τ₃ d d' c c' p q x) := by
  apply (SupportTrace.equiv τ c' p _ (SupportTrace.first e' hg) (q+1)).injective
  rw [comparison sq w.τ₁ d d' c c' p (SupportTrace.first e hf) (SupportTrace.first e' hg),
    SupportTrace.boundary_formula σ c (k p) e hf,
    SupportTrace.boundary_formula τ c' p e' hg,
    comparison sq w.τ₃ d d' c c' p (SupportTrace.last e hf) (SupportTrace.last e' hg),
    fibre_delta sq p w e e']

include c c' hf hg in
@[reassoc]
theorem derived_delta (q : ℕ) :
    (Horseshoe.longExact (direct σ) e).connecting q ≫ derived sq w.τ₁ d d' (q+1) =
      derived sq w.τ₃ d d' q ≫ (direct κ).map ((Horseshoe.longExact (direct τ) e').connecting q) :=
  (commutes_iff c c' _ _ _ _).mpr fun y x => stalk_delta sq d d' c c' y w e e' hf hg q x
end Oka.Grauert.BaseSquare
