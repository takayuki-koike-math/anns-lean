module

public import Oka.OpenExcisionComparison
public import Oka.OpenSupportEquality
public import Oka.AnalyticComposition

/-! Open excision in the analytic setting, with the induced morphism on thickenings and preservation of proper support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.OpenExcision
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

variable (U : Opens X)

def hol (A : Functions X) (U : Opens X) :
    Grauert.Map (onOpen A U) A (inclusion U) :=
  Grauert.Map.ofPull fun V t => ⟨ρ A.R (Open.cut U V) t,fun _ =>
    A.res (Open.cut U V) _ t⟩

def lift (T : Thickening R A) (U : Opens X) :
    Layers.Lift (openThick T U) T (hol A U) where
  σ := inclusionHom U R
  square V s := by
    apply (onOpen A U).ext
    intro p
    refine Eq.trans ?_ ((hol A U).ev _ p).symm
    let x : up U (down U V) := ⟨p.val.val,(up_mem U p.val).mpr p.property⟩
    exact (congrArg (A.ev x) (T.map_res (Open.cut U V) s)).trans
      (A.res (Open.cut U V) x (T.map V s))

def source : Layers.Lift (openThick T U) D ((hol A U).comp g) :=
  (lift T U).comp u

def sourceIso (h : moduleSupport M ⊆ U) (q : ℕ) :
    ((direct u.σ).rightDerived q).obj M ≅
      ((direct (source u U).σ).rightDerived q).obj (Open.restrict U M) :=
  excision U u.σ h q

theorem proper [T2Space Y] [LocallyCompactSpace Y]
    (h : ProperSupport f M) (c : moduleSupport M ⊆ U) :
    ProperSupport (inclusion U ≫ f) (Open.restrict U M) := by
  apply properSupport_iff.mpr
  intro K hK
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [support_eq]
  convert h.compact hK using 1
  ext x
  constructor
  · rintro ⟨z,⟨hz,hk⟩,rfl⟩
    exact ⟨hz,hk⟩
  · rintro ⟨hx,hk⟩
    exact ⟨⟨x,c hx⟩,⟨hx,hk⟩,rfl⟩
end Oka.Grauert.OpenExcision
