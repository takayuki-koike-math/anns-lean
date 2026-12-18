module

public import Oka.SupportTraceBoundary

/-! Normalization and functoriality in degree zero for a map proper on the support. -/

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
variable [T2Space X]

variable {M}

theorem stalk_natural (h : ProperSupport f M) (k : ProperSupport f N)
    (a : M ⟶ N) (x : G c (push σ M) p) :
    stalk σ c p N k (morph c p ((direct σ).map a) x) =
      aa (traceMap f p a) ⊤ (stalk σ c p M h x) := by
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  rw [morph_germ,stalk_germ,stalk_germ]
  exact CompactTrace.restrictTop_natural (Fiber f p) ((SheafOfModules.toSheaf R).map a)
    (pre f U) (contained p f hu) (upstairs σ M U s)

structure Comparison (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
    (c : ℂ →+* Coeff S ⊤) (p : Y) (q : ℕ) where
  iso : ∀ M : SheafOfModules.{0} R, ProperSupport f M → (source σ c p M q ≃+ target f p M q)
  natural : ∀ {M N : SheafOfModules.{0} R} (h : ProperSupport f M) (k : ProperSupport f N)
    (a : M ⟶ N) (x : source σ c p M q),
    iso N k (leftMap σ c p a q x) = rightMap f p a q (iso M h x)

def zero : Comparison σ c p 0 where
  iso M h := (StalkModule.ofIso c p (Grauert.zeroth σ M)).toAddEquiv.trans
    ((stalk σ c p M h).trans (Sheaf.H.equiv₀ (trace f p M)
      (isTerminalTop (α := Opens (Fiber f p)))).symm)
  natural {M N} h k a x := by
    let e := (Sheaf.H.equiv₀ (trace f p N) (isTerminalTop (α := Opens (Fiber f p)))).symm
    exact (congrArg (fun z => e (stalk σ c p N k z)) (ProperBase.zeroth_natural σ c p a x)).trans
      ((congrArg e (stalk_natural σ c p h k a _)).trans
        (Sheaf.H.equiv₀_symm_naturality (isTerminalTop (α := Opens (Fiber f p)))
          (traceMap f p a) _).symm)

variable (M)

theorem zero_germ (h : ProperSupport f M) (hu : p ∈ U) (s : Sec (push σ M) U) :
    (zero σ c p).iso M h
      (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (ProperBase.restrict σ p M hu s) := by
  let i := StalkModule.ofIso c p (Grauert.zeroth σ M)
  let e := (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
  change e (stalk σ c p M h (i (i.symm (germ c _ hu s)))) = _
  rw [LinearEquiv.apply_symm_apply,stalk_germ]
end Oka.Grauert.SupportTrace
