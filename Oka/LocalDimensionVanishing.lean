module

public import Oka.LocalDimensionImage
public import Oka.GrauertLocalRelativeVanishing

/-! Simultaneous vanishing near a point above the dimension of the supported fibre and the global bound on support. -/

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
  (h : ProperSupport f M) (s : SeparatedOnSupport f M) (m : Coherent R M)
include a b h s m

theorem support_bound (v : Bounded A (moduleSupport M) (n+q)) :
    Bounded B (moduleSupport (((direct u.σ).rightDerived q).obj M)) n :=
  (jump_bound a b g (support_analytic_thickening T a m) h s v).subset (support_le u a b h m s q)

theorem off_support (l : Bounded A (moduleSupport M ∩ Fiber f y) d) (k : d < q) :
    y ∉ moduleSupport (((direct u.σ).rightDerived q).obj M) := by
  intro hy
  obtain ⟨x,hx,e⟩ := support_le u a b h m s q hy
  subst y
  exact k.not_ge (Nat.cast_le.mp (hx.2.trans (l x ⟨hx.1,rfl⟩)))

theorem simultaneous (l : Bounded A (moduleSupport M ∩ Fiber f y) d) :
    ∃ P : Opens Y, y ∈ P ∧ ∀ q > d, ZeroOn (((direct u.σ).rightDerived q).obj M) P := by
  have o := open_bound a b g (support_analytic_thickening T a m) h s d
  refine ⟨⟨_,o⟩,l,fun q k => zeroOn_iff.mpr fun z hz => off_support u a b h s m hz k⟩

theorem vanishing (l : ∀ y, Bounded A (moduleSupport M ∩ Fiber f y) d) (k : d < q) :
    IsZero (((direct u.σ).rightDerived q).obj M) :=
  Leray.zero_support.mpr (eq_empty_of_forall_notMem fun y => off_support u a b h s m (l y) k)
end Oka.Grauert.LocalDimension
