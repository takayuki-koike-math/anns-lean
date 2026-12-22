module

public import ANNS.ChapterIII.BasisOrbits

/-! # Configurations of distinct points and their unordered fibers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4700

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff
namespace ANNS.ChapterIII.SteinCover.Basis

open ComplexTangent
variable {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {x : X}
    {K : Set X} {a : ℝ}

open ComplexGeometry Bumping.Support Oka.Stein Oka.Grauert Oka.Transfer
variable {J : Type}
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Bump Coherence
open ANNS.ChapterIII.SectionTopology
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {R : LocRingSpC} {D : J → Opens R.space}

open ANNS.ChapterIII.Bumping
local notation "Y" => R.space.toTopCat

open LocRingSpC Reduction
attribute [local instance] OpenLift.incl_open




variable {I L : Type} {T S : LocRingSpC} {f : R ⟶ T} {g : R ⟶ S}
    {F : I → Opens R.space}


namespace Configuration
variable {Z : Type} [TopologicalSpace Z] [T2Space Z] [Finite I]
    {W : Type}

def distinct (I Z : Type) [TopologicalSpace Z] [T2Space Z] [Finite I] :
    Opens (I → Z) where
  carrier := {x | Injective x}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    intro x (hx : Injective x)
    show ∀ᶠ z : I → Z in 𝓝 x, Injective z
    change ∀ᶠ z : I → Z in 𝓝 x, ∀ i j, z i = z j → i = j
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    filter_upwards [(isOpen_ne_fun (continuous_apply i) (continuous_apply j)).eventually_mem
      (show x i ≠ x j from mt (@hx i j) e)] with y hy he
    exact (hy he).elim

theorem perm_of_range (x y : distinct I Z) (e : range x.val = range y.val) :
    ∃ π : Equiv.Perm I, x.val ∘ π = y.val := by
  have h (i : I) : ∃ j, x.val j = y.val i := by
    show y.val i ∈ range x.val
    rw [e]
    exact mem_range_self _
  choose f hf using h
  have hy : Injective y.val := y.property
  have hi : Injective f := fun i j e => hy ((hf i).symm.trans ((congrArg x.val e).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext hf⟩

theorem relabel_distinct {m : distinct I Z → W}
    (e : ∀ x y, m x = m y ↔ range x.val = range y.val) :
    Relabel ⊤ (distinct I Z) m where
  stable π _ z hz := (show Injective z from hz).comp π.injective
  orbit x y := by
    rw [e]
    refine ⟨fun h => (perm_of_range x y h).imp (fun _ he => ⟨trivial,he⟩),?_⟩
    rintro ⟨π,_,he⟩
    rw [← he,π.surjective.range_comp]

end Configuration
end ANNS.ChapterIII.SteinCover.Basis
