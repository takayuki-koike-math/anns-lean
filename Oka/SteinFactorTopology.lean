module

public import Oka.SteinFactorRelation
public import Oka.ProperQuotientCountable

/-! The middle space is Hausdorff, locally compact and second countable, and its map to the base is proper and finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SteinFactor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs
variable {X Y W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
variable {A : Functions X} {B : Functions Y} {C : Functions W}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y}
variable {U D : Opens X} {V L : Opens Y}
variable {I : Type} [Fintype I]


theorem compact_out (hf : IsProperMap f) {K : Set Y} (hk : IsCompact K) :
    IsCompact ((δ f) ⁻¹' K) := by
  have e : (δ f) ⁻¹' K = point f '' (f ⁻¹' K) := by
    ext z
    exact ⟨fun h => ⟨select z,by
      change out (point f (select z)) ∈ K
      rw [point_select]
      exact h,point_select z⟩,by rintro ⟨x,hx,rfl⟩; exact hx⟩
  rw [e]
  exact (hf.isCompact_preimage hk).image (quotient f).continuous

theorem proper_out [T2Space Y] [LocallyCompactSpace Y] (hf : IsProperMap f) :
    IsProperMap (δ f) :=
  isProperMap_iff_isCompact_preimage.mpr ⟨(δ f).hom.continuous,fun _ => compact_out hf⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (hf : IsProperMap f)
include a b g hf

theorem locally_compact : LocallyCompactSpace (Middle f) := by
  have := hausdorff a b g hf
  have : WeaklyLocallyCompactSpace (Middle f) := by
    constructor
    intro z
    obtain ⟨K,hk,i⟩ := exists_compact_mem_nhds (δ f z)
    exact ⟨_,compact_out hf hk,((δ f).hom.continuous.tendsto z) i⟩
  infer_instance

theorem second_countable : SecondCountableTopology (Middle f) :=
  proper_countable (j := point f) (proper_point a b g hf) (quotient f).surjective

theorem finite_out : FiniteOver (δ f) where
  finite p := by
    rw [fibre_out]
    have := FibrePairs.finite a b g (analytic_univ A) (on_univ hf) p
    exact Set.finite_range _
  closed y D h := by
    have hc := (proper_out hf).isClosedMap _ D.isOpen.isClosed_compl
    refine ⟨⟨_,hc.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,hxy⟩
      exact hx (h ⟨x,hxy⟩)
    · intro x hx
      exact Classical.byContradiction fun hn => hx ⟨x,hn,rfl⟩

theorem card_out (p : Y) :
    (Fiber (δ f) p).ncard = Module.finrank ℂ (algebra a f univ p) := by
  rw [fibre_out,← component_number a b g (analytic_univ A) (on_univ hf) p]
  exact Set.ncard_range_of_injective (sheet_injective f p)
end Oka.Grauert.SteinFactor
