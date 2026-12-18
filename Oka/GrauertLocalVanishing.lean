module

public import Oka.GrauertLocalHausdorff

/-! The local upper bound for higher direct images is uniform over coherent modules with smaller support, with no second countability assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Stein.Open Locality
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M L : SheafOfModules.{0} R} {N : SheafOfModules.{0} S}
variable {f : TopCat.of X ⟶ TopCat.of Y}

variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)

theorem ZeroOn.upwards {V : Opens Y} {W : Opens V}
    (z : ZeroOn (Open.restrict V N) W) : ZeroOn N (up V W) := by
  apply zeroOn_iff.mpr
  rintro _ ⟨x,hx,rfl⟩ hs
  exact z.le_off hx ((open_support V x N).mpr hs)

theorem support_sub {U : Opens X} (j : moduleSupport L ⊆ moduleSupport M) :
    moduleSupport (Open.restrict U L) ⊆ moduleSupport (Open.restrict U M) := by
  rw [support_eq,support_eq]
  exact Set.preimage_mono j

variable [T2Space X] [T2Space Y]

theorem grauert_hausdorff_vanishing (a : Atlas A) (b : Atlas B) (h : ProperSupport f M) (p : Y) :
    ∃ (P : Opens Y) (d : ℕ), p ∈ P ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ d,
        ZeroOn (((direct u.σ).rightDerived q).obj L) P := by
  let _ := a.locallyCompact
  let _ := b.locallyCompact
  obtain ⟨V,U,_,v,s,t,e⟩ := h.countable_pair a b p ⊤ trivial
  let _ := V.isOpen.locallyCompactSpace
  let _ := (pre f V).isOpen.locallyCompactSpace
  let _ := U.isOpen.locallyCompactSpace
  obtain ⟨W,d,w,z⟩ := grauert_support_vanishing (targetSource u V U)
    (sub_atlas (sub_atlas a _) _) (sub_atlas b _) (h.targetSource V U e) ⟨p,v⟩
  refine ⟨up V W,d,(up_mem V ⟨p,v⟩).mpr w,?_⟩
  intro L j l q k
  apply ZeroOn.upwards
  apply ZeroOn.iso (targetSourceIso u V U ((support_sub j).trans e) q)
  exact z (support_sub (support_sub j)) (Open.coherent _ (Open.coherent _ l)) q k
end Oka.Grauert
