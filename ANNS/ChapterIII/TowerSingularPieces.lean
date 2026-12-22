module

public import ANNS.ChapterIII.TowerHypersurfaceTrace
public import ANNS.ChapterIII.CurveTowerResolution

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods

/-- A resolved neighbourhood of just one singular point. -/
def Spot (R : LocRingSpC) (x : R.space) : Prop :=
  ∃ U : Opens R.space, x ∈ U ∧ (U : Set R.space) ∩ singular R = {x} ∧
    Parallel.Resolvable (R.restrict U)

/-- Add isolated points outside a resolved open set. They may have
completely different models from the singularities inside that set. -/
theorem fill (h : IsComplexSpace R) (hr : Reduced R) (U : Opens R.space)
    (a : Parallel.Resolvable (R.restrict U))
    (g : ∀ x ∈ singular R, x ∉ U → Spot R x) : Parallel.Resolved R := by
  have := h.hausdorff
  have b : IsClosed (singular R ∩ (U : Set R.space)) := by
    rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro x hx
    by_cases s : x ∈ singular R
    · obtain ⟨V,hV,e,_⟩ := g x s (fun f => hx ⟨s,f⟩)
      refine ⟨V,?_,V.isOpen,hV⟩
      intro y hy z
      have hyx : y = x := e.le ⟨hy,z.1⟩
      exact hx (hyx ▸ z)
    · exact ⟨(singular R)ᶜ,compl_subset_compl.mpr inter_subset_left,
        (singular_closed R).isOpen_compl,s⟩
  apply clopen_charts h hr
  intro x hx
  by_cases e : x ∈ U
  · exact ⟨U,e,b,a⟩
  obtain ⟨V,hV,eq,d⟩ := g x hx e
  exact ⟨V,hV,by rw [inter_comm,eq];exact isClosed_singleton,d⟩

open Monomial.LocalCrossing

/-- Normal crossing germs away from separately resolved isolated points. -/
theorem nc_or_spot (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, Parallel.LocalModel R x ∨ Spot R x) :
    Parallel.Resolved R := by
  let U := goodPart R
  let j := R.inclusion U
  apply fill h hr U (Parallel.normal_crossing (space_out j h)
    (ReducedFunctions.reduced_open j hr) (on_good h hr)).witness
  intro x hx hu
  apply (g x hx).resolve_left
  intro l
  apply hu
  apply in_good (K := {x}) _ (mem_singleton x)
  rintro y ⟨rfl,_⟩
  exact (Parallel.local_iff h hr _).mp l

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
