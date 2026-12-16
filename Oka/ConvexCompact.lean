module

public import Oka.ConvexUniqueness
public import Oka.CompactDimensionZero

/-! A holomorphically convex space is Stein precisely when its compact analytic subsets are finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Convexity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {U V W : Opens X} {K L : Set X} {x : X} {I : Type} [Fintype I]

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)
include a

theorem finite_compact (h : IsStein A) (hk : IsCompact K) (ha : AnalyticSubset A K) :
    K.Finite := by
  apply (CohomologicalDimension.zero_iff a hk ha).mp
  apply Nat.eq_zero_of_le_zero
  apply (CohomologicalDimension.le_iff a hk 0).mpr
  exact fun i hi _ _ hM => h.theoremB hM hi

theorem no_compact (H : Convex A)
    (hc : ∀ K : Set X, IsCompact K → AnalyticSubset A K → K.Finite) : IsStein A := by
  apply (stein_iff a).mpr
  refine ⟨H,fun x y hn => ?_⟩
  by_contra! e
  have hf := hc _ (fibre_compact H (point A x))
    (analytic_fibre (projection H a) (atlas H a) (point A x))
  let F := Fiber (π A) (point A x)
  have : Finite F := hf.to_subtype
  have : ConnectedSpace F := isConnected_iff_connectedSpace.mp (connected H a (point A x))
  let u : F := ⟨x,rfl⟩
  let v : F := ⟨y,((same _ _ _).mpr e).symm⟩
  have h : u = v := isPreconnected_univ.subsingleton (mem_univ u) (mem_univ v)
  exact hn (congrArg Subtype.val h)

theorem compact_criterion :
    IsStein A ↔ Convex A ∧ ∀ K : Set X, IsCompact K → AnalyticSubset A K → K.Finite :=
  ⟨fun h => ⟨h.convex,fun _ => finite_compact a h⟩,fun h => no_compact a h.1 h.2⟩

theorem proper_from_stein [T1Space Y] (h : IsStein A) (b : Atlas B)
    {f : TopCat.of X ⟶ TopCat.of Y} (u : Map A B f) (hf : IsProperMap f) : FiniteOver f where
  finite y := finite_compact a h (hf.isCompact_preimage isCompact_singleton) (analytic_fibre u b y)
  closed y V i := by
    have d := hf.isClosedMap _ V.isOpen.isClosed_compl
    refine ⟨⟨_,d.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,he⟩
      exact hx (i ⟨x,he⟩)
    · intro x hx
      exact Classical.byContradiction fun hn => hx ⟨x,hn,rfl⟩
end Oka.Grauert.Convexity
