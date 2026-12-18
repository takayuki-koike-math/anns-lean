module

public import Oka.AnalyticDimensionGerm
public import Oka.NormalizeRegularChart
public import Oka.AnalyticGermPull
public import Oka.OpenExcisionAnalytic

/-! Restriction of germs and their pointwise Krull dimensions without any countability or separation hypotheses. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y} {x p : X} {y : Y}
variable {E F K : Set X} {U : Opens X}

theorem open_bijective (A : Functions X) (U : Opens X) (x : U) :
    Function.Bijective (onStalk (OpenExcision.hol A U) x) := by
  have e := U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x
  constructor
  · intro r s k
    obtain ⟨f,h⟩ := represents r
    obtain ⟨g,t⟩ := represents s
    have l := h.pull (OpenExcision.hol A U)
    rw [k] at l
    apply (h.congr (g := g) ?_).unique t
    change ∀ᶠ z in 𝓝 x.val, f z = g z
    rw [← e]
    exact l.eq (t.pull (OpenExcision.hol A U))
  intro r
  obtain ⟨f,h⟩ := represents r
  obtain ⟨g,t,w⟩ := hol_open_iff.mp h.hol
  obtain ⟨s,l⟩ := of_hol t
  exact ⟨s,((l.pull (OpenExcision.hol A U)).congr (Eventually.of_forall w)).unique h⟩

theorem open_comap (A : Functions X) (E : Set X) (x : U) :
    (vanishing (onOpen A U) (Subtype.val ⁻¹' E) x).comap (onStalk (OpenExcision.hol A U) x) =
      vanishing A E x.val := by
  ext r
  obtain ⟨f,h⟩ := represents r
  rw [Ideal.mem_comap,vanishes_iff (h.pull (OpenExcision.hol A U))]
  refine Iff.trans ?_ (vanishes_iff (E := E) (p := x.val) h).symm
  rw [← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq x]
  rfl

theorem localDim_restrict (A : Functions X) (E : Set X) (x : U) :
    localDim (onOpen A U) (Subtype.val ⁻¹' E) x = localDim A E x.val := by
  let e := RingEquiv.ofBijective (onStalk (OpenExcision.hol A U) x) (open_bijective A U x)
  apply Eq.symm
  apply ringKrullDim_eq_of_ringEquiv
  refine Ideal.quotientEquiv _ _ e ?_
  rw [← open_comap A E x]
  exact (Ideal.map_comap_of_surjective _ (open_bijective A U x).2 _).symm
end Oka.Grauert.AnalyticDimension
