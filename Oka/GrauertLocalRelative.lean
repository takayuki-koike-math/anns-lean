module

public import Oka.GrauertLocalSupport
public import Oka.GrauertLocalHausdorff

/-! Grauert's theorem for separated maps with no global separation or countability hypothesis on either analytic space. Separation is needed only between supported points of a common fibre. -/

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

namespace OpenExcision

theorem coherent [T2Space Y] (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (U : Opens X) [T2Space U] (e : moduleSupport M ⊆ U)
    (m : Coherent R M) (q : ℕ) : Coherent S (((direct u.σ).rightDerived q).obj M) := by
  let _ := b.locallyCompact
  apply coherent_via_iso (sourceIso u U e q)
  exact grauert_hausdorff_on_support (source u U) (a.open_atlas U) b
    (proper U h e) (Open.coherent U m) q

end OpenExcision

theorem grauert_separated_on_support (a : Atlas A) (b : Atlas B)
    (h : ProperSupport f M) (s : SeparatedOnSupport f M) (m : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) := by
  apply coherent_of_basis
  intro p P hp
  obtain ⟨V,U,i,v,t,k,e⟩ := h.separated_pair s a b p P hp
  let _ := (b.open_atlas V).locallyCompact
  refine ⟨V,i,v,coherent_via_iso (open_base_change u.σ V M q) ?_⟩
  exact OpenExcision.coherent (openLift u V) (a.open_atlas _) (b.open_atlas _)
    (h.on_hausdorff V) U e (Open.coherent _ m) q

theorem grauert_separated (a : Atlas A) (b : Atlas B) (h : IsProperMap f)
    (s : IsSeparatedMap f) (m : Coherent R M) (q : ℕ) :
    Coherent S (((direct u.σ).rightDerived q).obj M) :=
  grauert_separated_on_support u a b (properSupport_of_proper h M)
    (separated_on_support s) m q
end Oka.Grauert
