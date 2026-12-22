module

public import ANNS.ChapterIII.NormalCurveParameters
public import ANNS.ChapterIII.ComplexModels

/-! # ANNS III.2.142 via III.2.167. Jacobian criterion applied to a normal analytic germ of dimension at most one -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


variable {T S : LocRingSpC} {Z : Set R.space}

open Dimension IsLocalRing Normalization
variable {x : R.space}

open AnalyticGeometry.Jacobian

theorem regular_quotient {n : ℕ} {D : Opens (H n)}
    (J : DefiningIdeal (model D)) (q : J.base) (hh : J.IsCoherent)
    (hn : NormalPoint J.object q) (hd : localDim J.object q ≤ 1) :
    NonSingularAt J.object q := by
  have hf := J.finite_iff.mp hh.1 q.val
  obtain ⟨U,hq,m,s,hs⟩ := hf
  apply (tangent_criterion s J q (J.finite_iff.mp hh.1 q.val) hq (hs q.val hq)).mpr
  apply le_antisymm (tangent_bound s J q (J.finite_iff.mp hh.1 q.val) hq (hs q.val hq)).1
  obtain ⟨d,hv,b,hb⟩ := regular_at (J.model_space hh) hn hd
  choose t ht using fun i => J.germRestrict_surjective q (b i)
  have he : J.germRestrict q ∘ t = b := funext ht
  let _ := J.local_stalk q
  have e : Ideal.map (J.germRestrict q) (Ideal.span (range t)) =
      maximalIdeal (J.presheaf.stalk q) := by
    rw [Ideal.map_span,← Set.range_comp,he]
    exact hb.symm
  have eq := congrArg (Ideal.comap (J.germRestrict q)) e
  rw [Ideal.comap_map_of_surjective _ (J.germRestrict_surjective q),
    ← RingHom.ker_eq_comap_bot,J.germRestrict_ker] at eq
  have ht' := (J.comap_maximalIdeal q).symm.trans eq.symm
  rw [hs q.val hq] at ht'
  rw [hv]
  exact_mod_cast tangent_inject q.val (germs s hq) t ht'

theorem smooth_point (h : IsComplexSpace R) (hn : NormalPoint R x) (hd : localDim R x ≤ 1) :
    NonSingularAt R x := by
  let P := h.patch x
  have hn' : NormalPoint R (P.i.val.base P.center) := by rw [P.atCenter];exact hn
  have hd' : localDim P.ideal.object P.center ≤ 1 := by rw [← Dimension.open_eq P.i,P.atCenter];exact hd
  obtain ⟨n,hm⟩ := regular_quotient P.ideal P.center P.coherent
    (normal_transport (openStalk P.i P.center) hn') hd'
  have he := (ModeledAt.open_iff P.i).mpr hm
  rw [P.atCenter] at he
  exact ⟨n,he⟩

theorem smooth (h : IsComplexSpace R) (hn : NormalSpace R) (hd : ∀ x,localDim R x ≤ 1) :
    IsComplexManifold R :=
  (manifold_iff_nonSingular h).mpr (fun x => smooth_point h (hn x) (hd x))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization