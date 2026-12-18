module

public import Oka.GodementSequence
public import Oka.ProperBaseConnecting
public import Oka.GrauertVanishing

/-! Flasque underlying sheaves are acyclic for the derived module direct image. Application to the Godement row. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Godement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

theorem acyclic (k : TopCat.Sheaf.IsFlasque (under M)) (n : ℕ) :
    IsZero (im σ M (n+1)) := by
  apply ZeroOn.global
  intro y
  refine ⟨⊤,trivial,?_⟩
  apply derived_zeroOn
  intro W _ x hx
  exact ⟨W,le_rfl,hx,Resolution.exactOn _ _ (Cartan.flasque_acyclic n (Stein.Open.flasque _ k))⟩

variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)

theorem flasque_onto (k : TopCat.Sheaf.IsFlasque (under C.X₂)) (n : ℕ) :
    Function.Surjective (boundary σ c p e n) := by
  have hz := acyclic σ C.X₂ k n
  have : Epi ((Horseshoe.longExact (direct σ) e).connecting n) :=
    ((Horseshoe.longExact (direct σ) e).first n).exact.epi_f (hz.eq_of_tgt _ _)
  exact ComplexStalk.onto c p _

variable (d : ℂ →+* Coeff R ⊤)

theorem shift_onto (n : ℕ) :
    Function.Surjective (boundary σ c p (row_exact d M) n) :=
  flasque_onto σ c p (row_exact d M) (flasque d M) n
end Oka.Grauert.Godement
