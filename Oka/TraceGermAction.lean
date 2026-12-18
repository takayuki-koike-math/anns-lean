module

public import Oka.TraceScalarBoundary
public import Oka.ProperBaseFibreConnecting

/-! A base germ acts on the actual inverse-image sheaf on the fibre, without assuming properness. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

def fromSection (hu : p ∈ U) (a : Coeff S U) : trace f p M ⟶ trace f p M :=
  TraceScalar.actionOn M (contained p f hu) (pull σ U a)

theorem well_defined {hu : p ∈ U} {hv : p ∈ V} {a : Coeff S U} {b : Coeff S V}
    (e : StalkRing.germ S hu a = StalkRing.germ S hv b) :
    fromSection σ p M hu a = fromSection σ p M hv b := by
  obtain ⟨W,hw,i,j,h⟩ := StalkRing.common e
  exact TraceScalar.congr M (contained p f hu) (pull σ U a) (contained p f hv) (pull σ V b)
    (contained p f hw) (pre_le f i) (pre_le f j) (by rw [pull_res σ i a,pull_res σ j b,h])

theorem exists_action (z : StalkRing.stalk S p) :
    ∃ t : trace f p M ⟶ trace f p M, ∀ (U : Opens Y) (hu : p ∈ U) (a : Coeff S U),
      StalkRing.germ S hu a = z → t = fromSection σ p M hu a := by
  obtain ⟨V,_,hv,b,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
  exact ⟨fromSection σ p M hv b,fun _ _ _ e => well_defined σ p M e.symm⟩

def scalar (z : StalkRing.stalk S p) : trace f p M ⟶ trace f p M :=
  (exists_action σ p M z).choose

theorem scalar_germ (hu : p ∈ U) (a : Coeff S U) :
    scalar σ p M (StalkRing.germ S hu a) =
      TraceScalar.actionOn M (contained p f hu) (pull σ U a) :=
  (exists_action σ p M _).choose_spec U hu a rfl

theorem scalar_global (a : Coeff S ⊤) :
    scalar σ p M (StalkRing.global S p a) =
    CompactTrace.map (Fiber f p) (Serre.mult M (pull σ ⊤ a)) := by
  rw [StalkRing.global,scalar_germ]
  exact TraceScalar.global M (pull σ ⊤ a)
end Oka.Grauert.TraceGerm
