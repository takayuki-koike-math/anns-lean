module

public import Oka.ConvexLocalModel

/-! Cutting by finitely many global functions gives proper holomorphic maps to polydiscs near compact sets. -/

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

variable {D : Opens (I → ℂ)} {s : I → A.Global}

theorem proper_into (h : MapsTo (A.tuple s) U D) (hL : IsCompact L)
    (e : (U : Set X) = L ∩ A.tuple s ⁻¹' D) : IsProperMap (intoDomain h) := by
  let _ : LocallyCompactSpace D := D.isOpen.isLocallyClosed.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(intoDomain h).hom.continuous,?_⟩
  intro T hT
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : U → X) '' (intoDomain h ⁻¹' T) =
      L ∩ A.tuple s ⁻¹' (Subtype.val '' T) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(show y.val ∈ L ∩ A.tuple s ⁻¹' D from e ▸ y.property).1,_,hy,rfl⟩
    · rintro ⟨hx,t,ht,et⟩
      have hu : x ∈ U := by
        change x ∈ (U : Set X)
        rw [e]
        exact ⟨hx,show A.tuple s x ∈ D by rw [← et]; exact t.property⟩
      refine ⟨⟨x,hu⟩,?_,rfl⟩
      change intoDomain h ⟨x,hu⟩ ∈ T
      rwa [show intoDomain h ⟨x,hu⟩ = t from Subtype.ext et.symm]
  rw [he]
  exact hL.inter_right ((hT.image continuous_subtypeVal).isClosed.preimage (A.tuple_cont s))

theorem local_model [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (a : Atlas A) (H : Convex A) (hK : IsCompact K) :
    ∃ U : Opens X, K ⊆ U ∧ Nonempty (Model A U) := by
  obtain ⟨L,hL,i,_⟩ := exists_compact_between (H K hK) isOpen_univ (subset_univ _)
  obtain ⟨I,fi,s,r,R,hr,hk,away⟩ := barrier hL i
  let D := polydisc (0 : I → ℂ) R
  let U : Opens X := ⟨interior L ∩ A.tuple s ⁻¹' D,
    isOpen_interior.inter (D.isOpen.preimage (A.tuple_cont s))⟩
  have h : MapsTo (A.tuple s) U D := fun _ hx => hx.2
  have e : (U : Set X) = L ∩ A.tuple s ⁻¹' D := by
    ext x
    refine ⟨fun hx => ⟨interior_subset hx.1,hx.2⟩,fun hx => ⟨away x hx.1 ?_,hx.2⟩⟩
    intro j
    have d : A.tuple s x ∈ polydisc (0 : I → ℂ) R := hx.2
    simpa only [Metric.mem_ball,Pi.zero_apply,dist_zero_right] using! d j
  let _ : LocallyCompactSpace D := D.isOpen.isLocallyClosed.locallyCompactSpace
  refine ⟨U,?_,of_proper a (embeddings (domain_presentation D)).atlas (disc R)
    (intoMap a h) (proper_into h hL e)⟩
  intro x hx
  refine ⟨i (A.sub_hull _ hx),?_⟩
  change A.tuple s x ∈ polydisc (0 : I → ℂ) R
  intro j
  rw [Metric.mem_ball,Pi.zero_apply,dist_zero_right]
  exact (hk x hx j).trans (hr j)
end Oka.Grauert.Convexity
