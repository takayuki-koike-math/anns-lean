module

public import ANNS.ChapterIII.DeRhamRepresentatives

/-! # ANNS III.2.126. The image is exactly the classes admitting a closed representative of the specified type -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

variable [T2Space X] [CompactSpace X]
open Dolbeault

theorem pureMap_injective (hg : g.Kahler) (hk : p+q=k) :
    Function.Injective (pureMap g u hg hk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  let a := (harmonicIso g u.metric p q).symm c
  let v := P.asMixed ⊤ p q a.val
  have he : v ∈ boundaries u k :=
    (toClass_zero u (pureCycle u (representative_closed g u hg c) hk)).mp hc
  have ht : v ∈ totalHarmonic g u.metric k :=
    ⟨total_of_type (v := v) a.val.property.2 hk,(total_zero_iff g u hg v).mpr
      ((Partners.kernel_iff g u.metric _).mp a.property)⟩
  have hz := Submodule.disjoint_def.mp (harmonic_disjoint g u hg k) v ht he
  apply (harmonicIso g u.metric p q).symm.injective
  rw [map_zero]
  apply Subtype.ext
  exact (P.asMixed_injective ⊤ p q) (hz.trans (map_zero _).symm)

theorem pureMap_range (hg : g.Kahler) (hk : p+q=k) (c : Group u k) :
    c ∈ LinearMap.range (pureMap g u hg hk) ↔
      ∃ v : cycles u k, P.ofDegree p q v.val.val ∧ toClass u k v = c := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨pureCycle u (representative_closed g u hg y) hk,
      (representative g u p q y).val.property.2,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    let y : P.Form ⊤ p q := ⟨v.val.val,v.val.property,hv⟩
    have hc := ((pure_closed_iff u.metric hv).mp v.property.2).2
    have hb : P.dbar ⊤ p q y = 0 :=
      P.asMixed_injective ⊤ p (q+1) (hc.trans (map_zero _).symm)
    let t : DCycles P p q := ⟨y,hb⟩
    exact ⟨dolClass P p q t,pureMap_value g u hg hk t v.property.2⟩

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
