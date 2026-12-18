module

public import Oka.TraceBaseLevels

/-! Compatibility with both the quotient comparison and every transition of the infinitesimal neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable {J : Ideal (stalk S p)} (e : P p = J) (W : Equations S p J)
variable (hw : W.closedAt D) (k : zeros P ⊆ {p})

theorem identify_change (n : ℕ) (x : Adic.E u q c p M) :
    identify u q c p d a b hf l e W hw k n
      (LocalAdic.change u M q c p W a hw n (Submodule.Quotient.mk x)) =
      rightMap f p (TraceTower.π u d P M n) q (SupportTrace.equiv u.σ c p M hf q x) :=
  identify_specialize u q c p d a b hf l e W hw k n x

theorem identify_down (i n : ℕ) (x : ↥(cohomology u M q c p W (i+n))) :
    identify u q c p d a b hf l e W hw k n (LocalAdic.transition u M q c p W i n x) =
      rightMap f p (TraceTower.transition u d M l (Nat.le_add_left n i)) q
        (identify u q c p d a b hf l e W hw k (i+n) x) := by
  subst J
  obtain ⟨x,rfl⟩ := (excision u M q c p W a hw (i+n)).surjective x
  rw [LocalAdic.commute]
  unfold identify
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact TraceChart.atLevel_down u q c p d l (fits b W hw k) hf (Nat.le_add_left n i) x
end Oka.Grauert.TraceBase
