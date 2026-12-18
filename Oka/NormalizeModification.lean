module

public import Oka.NormalizeDescentLocus
public import Oka.NormalizeInverseGerms

/-! Proper modifications and analytic descent on an isomorphism locus. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

/-- A proper surjection which is biholomorphic above an open set
with dense inverse image. This rules out additional vertical components.
Density on the base follows from surjectivity and continuity. -/
structure IsModification (u : Grauert.Map B A j) : Prop where
  target : Atlas A
  source : Atlas B
  proper : IsProperMap j
  onto : Function.Surjective j
  generic : ∃ U : Opens X, Dense (j ⁻¹' (U : Set X)) ∧
    Chart (onOpen B (pre j U)) (onOpen A U) (Locality.part j U)

theorem IsNormalization.modification (h : IsNormalization u) : IsModification u :=
  ⟨h.target,h.source,h.proper,h.onto,regularOpen A,h.dense,h.regular⟩

theorem chart_descends (u : Grauert.Map B A j) (t : Function.Surjective j)
    (e : Chart (onOpen B (pre j U)) (onOpen A U) (Locality.part j U))
    (hp : p ∈ U) : DescendsAt u p := by
  have h : Function.Surjective (Locality.part j U) := by
    intro x
    obtain ⟨y,hy⟩ := t x.val
    exact ⟨⟨y,show j y ∈ U by rw [hy]; exact x.property⟩,Subtype.ext hy⟩
  let l : pre j U ≃ₜ U := (Equiv.ofBijective _ ⟨e.emb.injective,h⟩).toHomeomorphOfContinuousOpen
    e.emb.continuous e.emb.isOpenMap
  have k : Chart (onOpen B (pre j U)) (onOpen A U) l := e
  intro r hr
  let x : U := ⟨p,hp⟩
  have a : j (l.symm x).val = p := congrArg Subtype.val (l.apply_symm_apply x)
  have b : Hol (onOpen B (pre j U)) (l.symm x) (r ∘ Subtype.val) :=
    hol_onOpen.mpr (hr _ a)
  obtain ⟨f,hf,s⟩ := hol_open_iff.mp
    (chart_pull (k := SteinFactor.hom l.symm) (SteinFactor.chart_inverse k) b)
  refine ⟨f,hf,?_⟩
  filter_upwards [U.isOpen.mem_nhds hp] with z hz y hy
  subst z
  let w : pre j U := ⟨y,hz⟩
  exact (s (l w)).trans (congrArg (r ∘ Subtype.val) (l.symm_apply_apply w))
end Oka.Grauert.Normalize
