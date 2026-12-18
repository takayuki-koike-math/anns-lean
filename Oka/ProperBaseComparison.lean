module

public import Oka.ProperBaseShift

/-! Proper base change on stalks in all degrees for the ordinary inverse image of the underlying abelian sheaf. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable [T2Space X] (h : ProperAt f p)

def comparison : ∀ n : ℕ, Comparison σ c p n
  | 0 => zero σ c p h
  | n+1 => succ σ c p h (comparison n)

def equiv (q : ℕ) : source σ c p M q ≃+ target f p M q :=
  (comparison σ c p h q).iso M

variable {M}

theorem natural (a : M ⟶ N) (q : ℕ) (x : source σ c p M q) :
    equiv σ c p N h q (leftMap σ c p a q x) =
      rightMap f p a q (equiv σ c p M h q x) :=
  (comparison σ c p h q).natural a x

variable (M)

theorem germ_formula (hu : p ∈ U) (s : Sec (push σ M) U) :
    equiv σ c p M h 0
      (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (restrict σ p M hu s) :=
  zero_germ σ c p M h hu s

theorem resolution_formula (q : ℕ) (x : source σ c p (resolution M).X₃ q) :
    equiv σ c p M h (q+1) (boundary σ c p (resolution_exact M) q x) =
    fibreBoundary f p (resolution_exact M) q (equiv σ c p (resolution M).X₃ h q x) :=
  (shift σ c p M h (comparison σ c p h q)).choose_spec x

def proper (hf : IsProperMap f) (q : ℕ) :
    G c (((direct σ).rightDerived q).obj M) p ≃+
      (CompactTrace.inv (Fiber f p) (under M)).H q :=
  equiv σ c p M (of_proper p hf) q
end Oka.Grauert.ProperBase
