module

public import Oka.ProperBaseNatural

/-! Degree zero proper base change. The normalisation specifies the image of each germ. -/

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

structure Comparison (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (c : ℂ →+* Coeff S ⊤) (p : Y) (q : ℕ) where
  iso : ∀ M : SheafOfModules.{0} R, source σ c p M q ≃+ target f p M q
  natural : ∀ {M N : SheafOfModules.{0} R} (a : M ⟶ N) (x : source σ c p M q),
    iso N (leftMap σ c p a q x) = rightMap f p a q (iso M x)

variable [T2Space X] (h : ProperAt f p)

def zero : Comparison σ c p 0 where
  iso M := (StalkModule.ofIso c p (Grauert.zeroth σ M)).toAddEquiv.trans
    ((stalk σ c p M h).trans (Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens (Fiber f p)))).symm)
  natural {M N} a x := by
    let e := (Sheaf.H.equiv₀ (trace f p N) (isTerminalTop (α := Opens (Fiber f p)))).symm
    exact (congrArg (fun z => e (stalk σ c p N h z)) (zeroth_natural σ c p a x)).trans
      ((congrArg e (stalk_natural σ c p h a _)).trans
        (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens (Fiber f p)))
          (traceMap f p a) _).symm)

theorem zero_germ (hu : p ∈ U) (s : Sec (push σ M) U) :
    (zero σ c p h).iso M
      (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (restrict σ p M hu s) := by
  let i := StalkModule.ofIso c p (Grauert.zeroth σ M)
  let e := (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
  change e (stalk σ c p M h (i (i.symm (germ c _ hu s)))) = _
  rw [LinearEquiv.apply_symm_apply,stalk_germ]
end Oka.Grauert.ProperBase
