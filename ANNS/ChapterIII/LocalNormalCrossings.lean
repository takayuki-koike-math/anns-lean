module

public import ANNS.ChapterIII.PanelTransforms

/-! # ANNS III.2.73. Normal crossings depend only on the germ and can be restricted through an open immersion. -/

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

namespace Surface

open LocRingSpC Atlas PointBlowup Modification Resolution

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {M : Atlas X} {N : Atlas Y}

open Crossings

theorem normal_congr (h : A =ᶠ[𝓝 x] B) (ha : NormalAt R A x) : NormalAt R B x := by
  obtain ⟨a,s,hs,he⟩ := ha
  refine ⟨a,s,hs,?_⟩
  have ht : Tendsto a.i.val.base (𝓝 a.center) (𝓝 x) :=
    by
      have e : 𝓝 (a.i.val.base a.center) = 𝓝 x := congrArg _ a.atCenter
      rw [← e]
      exact a.i.val.base.hom.continuous.tendsto a.center
  filter_upwards [he,ht.eventually h] with q hq eq
  exact eq.symm.trans hq

theorem smaller {D V : Opens (H n)} (h : V ≤ D) :
    ∃ i : model V ⟶ model D, LocallyRingedSpace.IsOpenImmersion i.val ∧
      ∀ q : V, (i.val.base q).val = q.val := by
  obtain ⟨i,hi,e⟩ := sub_open (Euclidean.incl V) (Euclidean.incl D) (by
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨q.val,h q.property⟩,rfl⟩)
  exact ⟨i,hi,fun q ↦ congrArg (fun f : model V ⟶ (plain n).object ↦ f.val.base q) e⟩

theorem normal_restrict (i : R ⟶ T) [hi : LocallyRingedSpace.IsOpenImmersion i.val]
    {E : Set T.space} (h : NormalAt T E (i.val.base x)) :
    NormalAt R (i.val.base ⁻¹' E) x := by
  obtain ⟨a,s,hs,ha⟩ := h
  let S : Set a.V := a.i.val.base ⁻¹' range i.val.base
  have ho : IsOpen S := hi.base_open.isOpen_range.preimage a.i.val.base.hom.continuous
  let D : Opens (H a.dim) := ⟨Subtype.val '' S,a.V.isOpen.isOpenMap_subtypeVal _ ho⟩
  have hd : D ≤ a.V := by rintro _ ⟨q,_,rfl⟩;exact q.property
  let p : D := ⟨a.center.val,a.center,⟨x,a.atCenter.symm⟩,rfl⟩
  obtain ⟨j,hj,ej⟩ := smaller hd
  have hp : j.val.base p = a.center := Subtype.ext (ej p)
  have := comp_open j a.i
  obtain ⟨u,hu,eu⟩ := sub_open (j ≫ a.i) i (by
    rintro _ ⟨z,rfl⟩
    obtain ⟨q,hq,hz⟩ := z.property
    change j.val.base z ∈ S
    rwa [show j.val.base z = q from Subtype.ext ((ej z).trans hz.symm)])
  have e (q : D) : i.val.base (u.val.base q) = a.i.val.base (j.val.base q) :=
    congrArg (fun f : model D ⟶ T ↦ f.val.base q) eu
  have hx : u.val.base p = x := hi.base_open.injective
    ((e p).trans ((congrArg a.i.val.base hp).trans a.atCenter))
  refine ⟨⟨a.dim,D,u,hu,p,hx⟩,s,hs,?_⟩
  have ht : Tendsto j.val.base (𝓝 p) (𝓝 a.center) := by
    rw [← hp]; exact j.val.base.hom.continuous.tendsto _
  filter_upwards [ht.eventually ha] with q hq
  change i.val.base (u.val.base q) ∈ E ↔ ∃ k ∈ s, q.val k = a.center.val k
  rw [e,← ej q]
  exact hq

end Surface

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
