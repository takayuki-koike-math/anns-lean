module

public import ANNS.ChapterIII.ChartProbe
public import ANNS.ChapterIII.ReflectOrder

/-! # ANNS III.2.70. Lifting radial tests to control the order of arbitrary ideals. -/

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

namespace Modification

open LocRingSpC

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T}

open Atlas Oka ANNS.ChapterIII.VanishingOrder
open scoped ENat Weierstrass

variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {D W : Opens X}

open Cartier.Pullback

variable {Y : Type} [TopologicalSpace Y] {N : Atlas Y} {q : Y} {Z : Set Y}
    {u : N.object ⟶ M.object} {a : TestMap M p V} {b : TestMap N q ℂ} {v : V}

theorem lifted_order (e : u.val.base q = p) (h : ∀ t, u.val.base (b.fn t) = a.fn (ray v t))
    (hp : p ∈ D) (s : M.Ring D) :
    radial (a.probe (germAt M.object hp s)) v =
      pointOrder (b.probe (sharp u q (germAt M.object (show u.val.base q ∈ D by rw [e];exact hp) s))) := by
  let U : Opens Y := pre u D
  have hq : q ∈ U := show u.val.base q ∈ D by rw [e];exact hp
  let t : N.Ring U := u.val.c.app (op D) s
  have he : sharp u q (germAt M.object (show u.val.base q ∈ D from hq) s) =
      germAt N.object hq t := PresheafedSpace.stalkMap_germ_apply u.val.toHom D q hq s
  rw [he,a.probe_germ hp s,b.probe_germ hq t,radial_fun,one_variable]
  apply analyticOrderAt_congr
  filter_upwards [b.near hq] with z hz
  have hw : a.fn (ray v z) ∈ D := h z ▸ (show u.val.base (b.fn z) ∈ D from hz)
  refine (a.at_value s hw).trans (Eq.trans ?_ (b.at_value t hz).symm)
  exact (congrArg s.val (Subtype.ext (h z).symm)).trans (Atlas.pullback u D s ⟨b.fn z,hz⟩).symm

theorem reflects_of_lifts [FiniteDimensional ℂ V] (a : TestMap M p V)
    (ha : Function.Bijective a.probe)
    (lift : ∀ v : V, ∃ (q : Y) (_ : q ∈ Z) (b : TestMap N q ℂ), u.val.base q = p ∧
      ∀ t, u.val.base (b.fn t) = a.fn (ray v t)) : Reflects u Z p := by
  intro I m h z hz
  let e := RingEquiv.ofBijective _ ha
  rw [← le_pointOrder,← pointOrder_equiv e]
  apply le_pointOrder_iff.mpr
  intro v
  obtain ⟨q,hq,b,ep,hb⟩ := lift v
  obtain ⟨D,hp,s,rfl⟩ := M.object.space.presheaf.exists_germ_eq z
  change (m : ℕ∞) ≤ radial (a.probe (germAt M.object hp s)) v
  rw [lifted_order ep hb hp (show M.Ring D from s)]
  apply b.arc_order hq
  apply h q hq
  apply Ideal.mem_map_of_mem
  subst p
  exact hz

end Modification

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
