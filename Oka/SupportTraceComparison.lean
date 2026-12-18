module

public import Oka.SupportTraceShift

/-! Proper base change on the support, with functoriality for maps between any two such coefficients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportTrace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperSupport f M)

abbrev scalars : ℂ →+* Coeff R ⊤ := (pull σ ⊤).comp c

def comparison : ∀ n : ℕ, Comparison σ c p n
  | 0 => zero σ c p
  | n+1 => succ σ c p (scalars σ c) (comparison n)

def equiv (q : ℕ) : source σ c p M q ≃+ target f p M q :=
  (comparison σ c p q).iso M h

variable {M}

theorem natural (k : ProperSupport f N) (a : M ⟶ N) (q : ℕ) (x : source σ c p M q) :
    equiv σ c p N k q (leftMap σ c p a q x) =
      rightMap f p a q (equiv σ c p M h q x) :=
  (comparison σ c p q).natural h k a x

variable (M)

theorem germ_formula (hu : p ∈ U) (s : Sec (push σ M) U) :
    equiv σ c p M h 0
      (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (ProperBase.restrict σ p M hu s) :=
  zero_germ σ c p M h hu s

abbrev row := Godement.row (scalars σ c) M

omit [T2Space X] in
theorem row_exact : (row σ c M).ShortExact := Godement.row_exact _ M

omit [T2Space X] in
include h in
theorem proper_right : ProperSupport f (row σ c M).X₃ :=
  Godement.proper_right (scalars σ c) h

omit [T2Space X] in
theorem row_onto (q : ℕ) :
    Function.Surjective (boundary σ c p (row_exact σ c M) q) :=
  Godement.shift_onto σ c p M (scalars σ c) q

theorem row_formula (q : ℕ) (x : source σ c p (row σ c M).X₃ q) :
    equiv σ c p M h (q+1) (boundary σ c p (row_exact σ c M) q x) =
    fibreBoundary f p (row_exact σ c M) q
      (equiv σ c p (row σ c M).X₃ (proper_right σ c M h) q x) :=
  (shift σ c p M h (scalars σ c) (comparison σ c p q)).choose_spec x
end Oka.Grauert.SupportTrace
