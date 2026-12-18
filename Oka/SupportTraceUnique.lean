module

public import Oka.SupportTraceComparison
public import Oka.ProperBaseBoundary

/-! Uniqueness and equality with the previous comparison when the entire map is proper. -/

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

theorem unique
    (t : ∀ (M : SheafOfModules.{0} R), ProperSupport f M → ∀ q : ℕ,
      source σ c p M q → target f p M q)
    (base : ∀ (M : SheafOfModules.{0} R) (h : ProperSupport f M)
      (U : Opens Y) (hu : p ∈ U) (s : Sec (push σ M) U),
      t M h 0 (morph c p (Grauert.zeroth σ M).inv (germ c _ hu s)) =
        (Sheaf.H.equiv₀ (trace f p M) (isTerminalTop (α := Opens (Fiber f p)))).symm
          (ProperBase.restrict σ p M hu s))
    (step : ∀ (M : SheafOfModules.{0} R) (h : ProperSupport f M) (q : ℕ)
      (x : source σ c p (row σ c M).X₃ q),
      t M h (q+1) (boundary σ c p (row_exact σ c M) q x) =
        fibreBoundary f p (row_exact σ c M) q
          (t (row σ c M).X₃ (proper_right σ c M h) q x))
    (q : ℕ) (x : source σ c p M q) :
    t M h q x = equiv σ c p M h q x := by
  induction q generalizing M with
  | zero =>
    obtain ⟨y,rfl⟩ := (StalkModule.ofIso c p (Grauert.zeroth σ M)).symm.surjective x
    obtain ⟨U,_,hu,s,rfl⟩ := repr y (show p ∈ (⊤ : Opens Y) from trivial)
    exact (base M h U hu s).trans (germ_formula σ c p M h hu s).symm
  | succ q ih =>
    obtain ⟨y,rfl⟩ := row_onto σ c p M q x
    rw [step,row_formula,ih]

theorem agrees (hf : IsProperMap f) (q : ℕ) (x : source σ c p M q) :
    equiv σ c p M h q x = ProperBase.proper σ c p M hf q x := by
  symm
  refine unique σ c p M h (fun L _ n => ⇑(ProperBase.proper σ c p L hf n)) ?_ ?_ q x
  · exact fun L _ _ hu s => ProperBase.germ_formula σ c p L (of_proper p hf) hu s
  · exact fun L _ n y => ProperBase.boundary_formula σ c p (row_exact σ c L) (of_proper p hf) n y
end Oka.Grauert.SupportTrace
