module

public import ANNS.ChapterIII.PointLiftUniversal
public import ANNS.ChapterIII.CurveResolveNormalization

/-! # ANNS III.2.71–72. A singular point of a reduced complex space has nonprincipal maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2080000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open ANNS.ChapterIII.ComplexTangent
open Modification Cartier Cartier.Pullback IdentityGluing
open Dimension Reduction LocalCoordinates IsLocalRing
open Atlas.Ramification (FiniteMap)
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {R T S L N : LocRingSpC} {n m d : ℕ} {x : R.space} {y : T.space} {z : S.space}
    {π : T ⟶ R} {q : S ⟶ T} {f : N ⟶ R} {u : N ⟶ T} {v : N ⟶ S}
    {A W E K : Set R.space}

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian

theorem regular_generators {D : Opens (H n)} (J : DefiningIdeal (model D)) (q : J.base)
    (hf : J.FiniteAt q.val) (b : Fin d → LocalRing J.object q)
    (hb : let _ := J.local_stalk q; maximalIdeal (J.presheaf.stalk q) = Ideal.span (range b))
    (hd : (d : WithBot ℕ∞) ≤ localDim J.object q) : NonSingularAt J.object q := by
  obtain ⟨U,hq,m,s,hs⟩ := hf
  have ht := hs q.val hq
  have hf' : J.FiniteAt q.val := ⟨U,hq,m,s,hs⟩
  apply (tangent_criterion s J q hf' hq ht).mpr
  apply le_antisymm (tangent_bound s J q hf' hq ht).1
  choose t h using fun j => J.germRestrict_surjective q (b j)
  let _ := J.local_stalk q
  have he : (Ideal.span (range t)).map (J.germRestrict q) =
      maximalIdeal (J.presheaf.stalk q) := by
    rw [Ideal.map_span,← range_comp,show J.germRestrict q ∘ t = b from funext h]
    exact hb.symm
  have hi := congrArg (Ideal.comap (J.germRestrict q)) he
  rw [Ideal.comap_map_of_surjective _ (J.germRestrict_surjective q),
    ← RingHom.ker_eq_comap_bot,J.germRestrict_ker,ht] at hi
  have hw := (J.comap_maximalIdeal q).symm.trans hi.symm
  exact le_trans (by exact_mod_cast tangent_inject q.val (germs s hq) t hw) hd

theorem regular_principal (h : IsComplexSpace R)
    (hp : (maximalIdeal (LocalRing R x)).IsPrincipal)
    (hd : 1 ≤ localDim R x) : NonSingularAt R x := by
  let P := h.patch x
  obtain ⟨a,ha⟩ := (Submodule.isPrincipal_iff _).mp (show
    (maximalIdeal (LocalRing R (P.i.val.base P.center))).IsPrincipal by rwa [P.atCenter])
  let _ : IsLocalRing (LocalRing P.ideal.object P.center) := P.ideal.local_stalk P.center
  let e := openStalk P.i P.center
  let b := fun _ : Fin 1 => e a
  have hb : maximalIdeal (LocalRing P.ideal.object P.center) = Ideal.span (range b) := by
    have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective e.toRingHom e.surjective
    have hs : Ideal.map e.toRingHom (maximalIdeal (LocalRing R (P.i.val.base P.center))) =
        maximalIdeal (LocalRing P.ideal.object P.center) := by
      rw [← Ideal.map_comap_of_surjective e.toRingHom e.surjective (maximalIdeal _),
        maximalIdeal_comap]
    rw [← hs,show maximalIdeal _ = Ideal.span {a} from ha,Ideal.map_span,image_singleton]
    rw [show range b = {e a} from range_const]
    rfl
  have hd' : ((1 : ℕ) : WithBot ℕ∞) ≤ localDim P.ideal.object P.center := by
    rw [← Dimension.open_eq P.i,P.atCenter,Nat.cast_one]
    exact hd
  obtain ⟨k,hk⟩ := regular_generators P.ideal P.center
    (P.ideal.finite_iff.mp P.coherent.1 _) b hb hd'
  have hi := (ModeledAt.open_iff P.i).mpr hk
  rw [P.atCenter] at hi
  exact ⟨k,hi⟩

theorem nonprincipal (h : IsComplexSpace R) (hr : Reduced R) (hx : x ∈ singular R) :
    ¬ (maximalIdeal (LocalRing R x)).IsPrincipal := by
  intro hp
  apply hx
  apply regular_principal h hp
  obtain ⟨k,hk⟩ := local_finite h x
  have hk' : 1 ≤ k := by
    by_contra! e
    rw [show k = 0 by omega,Nat.cast_zero] at hk
    obtain ⟨z,hz,hz'⟩ := (dense_outside h hr).inter_open_nonempty _
      ((zero_iff_isolated h x).mp hk) ⟨x,rfl⟩
    exact hz' ((show z = x from hz).symm ▸ hx)
  rw [hk]
  exact_mod_cast hk'

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup
