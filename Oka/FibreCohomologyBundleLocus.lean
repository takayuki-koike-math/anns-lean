module

public import Oka.FibreCohomologyBundleRanks

/-! A generic condition on every reduced closed subspace for a coefficient morphism. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {M N L K : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q r : ℕ}
variable {u : M ⟶ N}
variable {ι α : Type} [Finite ι] {H : Y → α}

def AdaptedAt (f : X ⟶ Y) (u : M ⟶ N) (k : Z ⟶ Y) (z : Z) : Prop :=
  Generic.OnBase f M k z ∧ Generic.OnBase f N k z ∧
    ∀ᶠ w in 𝓝 z, cokernels f u (k.base w) = cokernels f u (k.base z)

theorem adapted_iff : Adapted f u k ↔ ∀ z, AdaptedAt f u k z := by
  refine ⟨fun a z => ⟨a.source z,a.target z,?_⟩,fun t =>
    ⟨fun z => (t z).1,fun z => (t z).2.1,
      (IsLocallyConstant.iff_eventually_eq _).mpr (fun z => (t z).2.2)⟩⟩
  exact (IsLocallyConstant.iff_eventually_eq _).mp a.locally_constant z

variable (u : M ⟶ N) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ProperSupport f.base N) (n : Coherent X.R N)
include h m l n

theorem general : General Y (fun _ i z => AdaptedAt f u i z) :=
  (Generic.general_on_closed h m).and
    ((Generic.general_on_closed l n).and (general_constant (cokernels_stratified u h m l n)))

theorem along (i : D ⟶ Z) (t : ∀ p, AdaptedAt f u k (i.base p)) : Adapted f u (i ≫ k) := by
  refine ⟨Generic.OnBase.restrict h m i (fun p => (t p).1),
    Generic.OnBase.restrict l n i (fun p => (t p).2.1),?_⟩
  exact (IsLocallyConstant.iff_eventually_eq _).mpr (fun p =>
    (i.base.hom.continuous.tendsto p).eventually (t p).2.2)
end Oka.Grauert.AnalyticSpace.Cohomology.FibreMap
