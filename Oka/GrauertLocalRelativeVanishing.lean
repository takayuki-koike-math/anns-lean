module

public import Oka.GrauertLocalRelative
public import Oka.GrauertLocalVanishing

/-! Local uniform vanishing only needs separation along the supported points of each fibre. -/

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

theorem OpenExcision.bound [T2Space Y] (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (U : Opens X) [T2Space U]
    (e : moduleSupport M ⊆ U) (p : Y) :
    ∃ (P : Opens Y) (d : ℕ), p ∈ P ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ d,
        ZeroOn (((direct u.σ).rightDerived q).obj L) P := by
  let _ := b.locallyCompact
  obtain ⟨P,d,i,k⟩ := grauert_hausdorff_vanishing (OpenExcision.source u U)
    (a.open_atlas U) b (OpenExcision.proper U h e) p
  refine ⟨P,d,i,?_⟩
  intro L j l q z
  exact ZeroOn.iso (OpenExcision.sourceIso u U (j.trans e) q)
    (k (support_sub j) (Open.coherent _ l) q z)

theorem grauert_separated_vanishing (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (s : SeparatedOnSupport f M) (p : Y) :
    ∃ (P : Opens Y) (d : ℕ), p ∈ P ∧ ∀ {L : SheafOfModules.{0} R},
      moduleSupport L ⊆ moduleSupport M → Coherent R L → ∀ q ≥ d,
        ZeroOn (((direct u.σ).rightDerived q).obj L) P := by
  obtain ⟨V,U,_,v,t,k,e⟩ := h.separated_pair s a b p ⊤ trivial
  let _ := (b.open_atlas V).locallyCompact
  obtain ⟨W,d,w,z⟩ := OpenExcision.bound (openLift u V) (a.open_atlas _)
    (b.open_atlas _) (h.on_hausdorff V) U e ⟨p,v⟩
  refine ⟨up V W,d,(up_mem V ⟨p,v⟩).mpr w,?_⟩
  intro L j l q r
  exact ZeroOn.upwards (ZeroOn.iso (open_base_change u.σ V L q)
    (z (support_sub j) (Open.coherent _ l) q r))
end Oka.Grauert
