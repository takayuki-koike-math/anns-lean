module

public import ANNS.ChapterIII.ConnectedRegularLocus
public import ANNS.ChapterIII.IrreducibleSpace
public import ANNS.ChapterIII.HolomorphicDimension
public import ANNS.ChapterIII.ReductionMap

/-! # ANNS III.2.45. The open set W in the underlying space, including for nonreduced spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Components

open Reduction

variable {E F Z : Set R.space} {p : R.space}

open SmoothLocus

def regularSet (R : LocRingSpC) : Set R.space :=
  (topology R).symm ⁻¹' regular (object R)

theorem regularSet_eq (R : LocRingSpC) :
    regularSet R = topology R '' regular (object R) := by
  ext z
  exact ⟨fun hz ↦ ⟨_,hz,(topology R).apply_symm_apply z⟩,fun ⟨p,hp,e⟩ ↦ by
    subst z
    simpa only [regularSet,mem_preimage,Homeomorph.symm_apply_apply]⟩

theorem regularSet_open (R : LocRingSpC) : IsOpen (regularSet R) :=
  (regular_open _).preimage (topology R).symm.continuous

theorem whole_part (h : IsComplexSpace R) : regularSet R = regularPart R Set.univ := by
  rw [regularSet_eq]
  change (nil R).j '' regular (nil R).object = _
  rw [nil_eq h]
  rfl

theorem regular_iff (h : IsComplexSpace R) :
    p ∈ regularSet R ↔ ∃ n, At R univ p n := by
  rw [whole_part h,regularPart_iff]

theorem dimension_at (h : IsComplexSpace R) (hp : At R univ p n) :
    Dimension.localDim R p = n := by
  obtain ⟨q,rfl,hm⟩ := hp
  rw [← Dimension.germ_top_dim h]
  exact (Dimension.closed_germ (R := R) univ q).symm.trans (Dimension.smooth hm)

theorem domain (hm : NonSingularAt R p) : IsDomain (LocalRing R p) := by
  obtain ⟨n,hn⟩ := hm
  exact Function.Injective.isDomain hn.germs hn.germs.injective

theorem irreducible_at (h : IsComplexSpace R) (hp : p ∈ regularSet R) :
    Branches.IrreducibleAt R p :=
  (Branches.domain_iff h p).mpr (domain hp)

theorem manifold_reduced (h : IsComplexManifold R) : Reduced R := by
  intro p
  have := domain (h.chart p)
  infer_instance

theorem manifold_regular (h : IsComplexManifold R) : regularSet R = univ := by
  apply eq_univ_of_forall
  intro x
  let e := fixed (manifold_reduced h)
  obtain ⟨n,hn⟩ := h.chart x
  change NonSingularAt (object R) ((topology R).symm x)
  refine ⟨n,hn.ofIsoAt e.symm ?_⟩
  apply (topology R).injective
  rw [(topology R).apply_symm_apply]
  exact congrArg (fun f : R ⟶ R ↦ f.val.base x) e.inv_hom_id

end Components

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
