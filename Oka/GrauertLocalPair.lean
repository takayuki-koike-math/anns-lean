module

public import Oka.GrauertLocalCountable
public import Oka.OpenExcisionAnalytic

/-! Simultaneous countable neighbourhoods of a base point and the support over it, including empty fibres and noncompact ambient fibres. -/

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

theorem ProperSupport.countable_pair (h : ProperSupport f M) (a : Atlas A) (b : Atlas B)
    (p : Y) (D : Opens Y) (hp : p ∈ D) :
    ∃ (V : Opens Y) (U : Opens (pre f V)), V ≤ D ∧ p ∈ V ∧
      SecondCountableTopology V ∧ SecondCountableTopology U ∧
      moduleSupport (Open.restrict (pre f V) M) ⊆ U := by
  obtain ⟨K,i,k⟩ := a.countable_compact (h.compact (isCompact_singleton (x := p)))
  obtain ⟨P,hp',l⟩ := h.neighbourhood (y := p) K fun x hx e => i ⟨hx,e⟩
  obtain ⟨V,j,v,z⟩ := b.countable_basis p (D ⊓ P) ⟨hp,hp'⟩
  refine ⟨V,down (pre f V) K,j.trans inf_le_left,v,z,countable_subtype,?_⟩
  intro x hx
  exact l x.val (pre_le f (j.trans inf_le_right) x.property)
    (support_restrict _ _ hx)

abbrev targetSource (V : Opens Y) (U : Opens (pre f V)) :=
  OpenExcision.source (openLift u V) U

def targetSourceIso (V : Opens Y) (U : Opens (pre f V))
    (e : moduleSupport (Open.restrict (pre f V) M) ⊆ U) (q : ℕ) :
    Open.restrict V (((direct u.σ).rightDerived q).obj M) ≅
      ((direct (targetSource u V U).σ).rightDerived q).obj
        (Open.restrict U (Open.restrict (pre f V) M)) :=
  open_base_change u.σ V M q ≪≫ OpenExcision.sourceIso (openLift u V) U e q

theorem ProperSupport.targetSource [T2Space Y] [LocallyCompactSpace Y] (h : ProperSupport f M)
    (V : Opens Y) (U : Opens (pre f V)) (e : moduleSupport (Open.restrict (pre f V) M) ⊆ U) :
    ProperSupport (inclusion U ≫ part f V) (Open.restrict U (Open.restrict (pre f V) M)) :=
  let _ := V.isOpen.locallyCompactSpace
  OpenExcision.proper U (h.restrict V) e
end Oka.Grauert
