module

public import ANNS.ChapterIII.UnramifiedProjection
public import ANNS.ChapterIII.EvenHolomorphicCover
public import ANNS.ChapterIII.ComplexCoverings
public import ANNS.ChapterIII.LiftImmersion

/-! # ANNS III.2.43. The lifted complex structure on an unramified projection in its ambient coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

open ComplexGeometry ComplexGeometry.Atlas ComplexGeometry.Atlas.Ramification

variable {U : Set (Space m)} {A : Set (Space n)} {f : Space n → Space m}

def projectOver (f : Space n → Space m) (A : Set (Space n)) (U : Set (Space m))
    (z : overSet f A U) := f z

structure RegularProjection (f : Space n → Space m) (A : Set (Space n)) (U : Set (Space m)) : Prop where
  base : IsOpen U
  cover : IsCoveringMap (onBase f A U)
  sheets : ∀ z ∈ overSet f A U, LocalSheet f A z

namespace RegularProjection

variable (h : RegularProjection f A U)

include h in
theorem toCover : IsCoveringMapOn (projectOver f A U) U :=
  IsCoveringMapOn.of_isCoveringMap_subtype h.base (fun z ↦ z.property.2) h.cover

include h in
theorem localHomeo : IsLocalHomeomorph (projectOver f A U) :=
  h.base.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp h.cover.isLocalHomeomorph

def atlas (h : RegularProjection f A U) : Atlas (overSet f A U) :=
  Lift.atlas (plain m) h.localHomeo

theorem pure : h.atlas.Pure m := fun _ ↦ rfl

theorem manifold : IsComplexManifold h.atlas.object := h.atlas.manifold

theorem regular : h.atlas.Regular (plain m) (projectOver f A U) :=
  Lift.projection _ _

theorem localIso (z : overSet f A U) :
    LocalIso h.atlas (plain m) (projectOver f A U) z := by
  let he := h.localHomeo
  refine ⟨h.regular z,he.localInverseAt z,(Lift.localBiholo _ he).2 z,?_,?_⟩
  · filter_upwards [(he.localInverseAt z).open_target.mem_nhds he.self_mem_localInverseAt_target]
      with w hw
    exact (congrArg (he.localInverseAt z) (congrFun (he.localInverseAt_symm z) w).symm).trans
      ((he.localInverseAt z).right_inv hw)
  filter_upwards [(he.localInverseAt z).open_source.mem_nhds he.apply_self_mem_localInverseAt_source]
    with y hy
  exact he.apply_localInverseAt_of_mem hy

theorem unramified : UnramifiedOn h.atlas (plain m) (projectOver f A U) U :=
  ⟨h.base,h.toCover,fun z _ ↦ h.localIso z⟩

end RegularProjection

end ANNS.ChapterIII.Parametrization
