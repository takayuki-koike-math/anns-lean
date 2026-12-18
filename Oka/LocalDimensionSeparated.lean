module

public import Oka.LocalDimensionDirect
public import Oka.LocalDimensionAnalytic

/-! Proof of the geometric and cohomological estimates with separation only on the support within each fibre. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality AnalyticDimension
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}
variable {D : Set Y} {V : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable {q d n k : ℕ}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {T : Thickening R A} {H : Thickening S B} {g : Map A B f}

variable (u : Layers.Lift T H g) (a : Atlas A) (b : Atlas B)
  (h : ProperSupport f M) (m : Coherent R M)
include a b h m

theorem control_hausdorff [T2Space X] [T2Space Y] (q : ℕ) (y : Y) :
    Control u M q y := by
  let _ := a.locallyCompact
  let _ := b.locallyCompact
  obtain ⟨V,U,_,v,s,t,e⟩ := h.countable_pair a b y ⊤ trivial
  apply control_target u (z := ⟨y,v⟩)
  apply control_source (openLift u V) e
  exact control_small (targetSource u V U) ((a.open_atlas _).open_atlas U) (b.open_atlas V)
    (h.targetSource V U e) (Open.coherent _ (Open.coherent _ m)) q _

variable (s : SeparatedOnSupport f M)
include s

theorem control (q : ℕ) (y : Y) : Control u M q y := by
  obtain ⟨V,U,_,v,t,k,e⟩ := h.separated_pair s a b y ⊤ trivial
  let _ := (b.open_atlas V).locallyCompact
  apply control_target u (z := ⟨y,v⟩)
  apply control_source (openLift u V) e
  exact control_hausdorff (targetSource u V U) ((a.open_atlas _).open_atlas U) (b.open_atlas V)
    (OpenExcision.proper U (h.on_hausdorff V) e) (Open.coherent _ (Open.coherent _ m)) q _

theorem support_le (q : ℕ) :
    moduleSupport (((direct u.σ).rightDerived q).obj M) ⊆ jump A f (moduleSupport M) q :=
  fun y => (control u a b h m s q y).2

theorem local_support (hy : y ∈ moduleSupport (((direct u.σ).rightDerived q).obj M)) :
    ∃ x ∈ stratum A f (moduleSupport M) q, f x = y ∧
      localDim B (moduleSupport (((direct u.σ).rightDerived q).obj M)) y + q ≤
        localDim A (moduleSupport M) x := by
  have i := support_le u a b h m s q
  obtain ⟨x,hx,k,l⟩ := (control u a b h m s q y).1 (i hy)
  exact ⟨x,hx,k,(add_le_add_left (localDim_mono B (Eventually.of_forall fun _ w => i w)) _).trans l⟩
end Oka.Grauert.LocalDimension
