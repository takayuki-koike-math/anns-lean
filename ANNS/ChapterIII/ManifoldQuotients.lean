module

public import ANNS.ChapterIII.ClosedChartIso

/-! # ANNS III.2.31. Every closed subspace of a complex manifold is a complex space -/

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

open ClosedChart

theorem DefiningIdeal.quotientModeled (J : DefiningIdeal R) (hr : Modeled R)
    (h : LocallyFinitelyGenerated J.asModule) (p : J.base) : QuotientModeledAt J.object p := by
  obtain ⟨U,hp,n,s,hs⟩ := h p.val
  let a := (hr.restrict U).patches ⟨p.val,hp⟩
  let i := a.i ≫ LocRingSpC.inclusion R U
  have hi : ∀ x, i.val.base x ∈ U := fun x ↦ (show U from a.i.val.base x).property
  have : LocallyRingedSpace.IsOpenImmersion i.val := by
    have := OpenLift.incl_open R U
    change LocallyRingedSpace.IsOpenImmersion (a.i.val ≫ (LocRingSpC.inclusion R U).val)
    infer_instance
  let K := modelIdeal J i hi s
  have hk := coherent J i hi s (Atlas.domain a.V).coherent
  have hmatch := matching J i hi s hs
  refine ⟨window J i,?_,a.dim,a.V,K,hk,⟨iso J K i hmatch⟩⟩
  exact ⟨a.center,congrArg (fun v : U ↦ v.val) a.atCenter⟩

theorem DefiningIdeal.isComplexSpace (J : DefiningIdeal R) (hr : IsComplexManifold R)
    (h : LocallyFinitelyGenerated J.asModule) : IsComplexSpace J.object := by
  let := hr.hausdorff
  let := hr.countable
  exact ⟨inferInstanceAs (T2Space J.support),inferInstanceAs (SecondCountableTopology J.support),
    J.quotientModeled hr.chart h⟩

theorem Atlas.vanishing_space {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {S : Set X} (h : A.AnalyticSubset S) :
    IsComplexSpace (A.vanishing S).object :=
  (A.vanishing S).isComplexSpace A.manifold (vanishing_coherent h).1

end ANNS.ChapterIII.ComplexGeometry
