module

public import ANNS.ChapterII.ResolutionRowComparison
public import ANNS.ChapterII.FineConnectingFormula

/-! # ANNS II.3.47, II.3.49, II.3.80. Naturality of representatives and a boundary computed in the target resolution. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionRow

universe u
open HomologicalComplex MayerVietoris
local instance identityForget : HasForget₂ Ab.{u} Ab.{u} := ⟨𝟭 _,rfl⟩
local instance identityAdditive : (forget₂ Ab.{u} Ab.{u}).Additive :=
  inferInstanceAs (𝟭 Ab.{u}).Additive
local instance identityHomology : (forget₂ Ab.{u} Ab.{u}).PreservesHomology :=
  inferInstanceAs (𝟭 Ab.{u}).PreservesHomology

theorem rep_map {K : CochainComplex AddCommGrpCat.{u} ℕ} (n : ℕ) {L : CochainComplex (AddCommGrpCat.{u}) ℕ} (f : K ⟶ L)
    (a : K.X n) (ha : K.d n (n+1) a = 0) (hb : L.d n (n+1) (f.f n a) = 0) :
    homologyMap f n (cocycleClass K n a ha) = cocycleClass L n (f.f n a) hb := by
  let z := K.cyclesMk (i := n) a (n+1) (by simp) ha
  refine (ConcreteCategory.congr_hom (homologyπ_naturality f n) z).trans ?_
  apply congrArg (L.homologyπ n)
  apply (AddCommGrpCat.mono_iff_injective _).mp (inferInstance : Mono (L.iCycles n))
  exact (ConcreteCategory.congr_hom (cyclesMap_i f n) z).trans
    ((congrArg (f.f n) (K.i_cyclesMk _ _ _ _)).trans (L.i_cyclesMk _ _ _ _).symm)

theorem target_lift {T B : ShortComplex (CochainComplex AddCommGrpCat.{u} ℕ)}
    (p : T ⟶ B) (hB : B.ShortExact) (q : ℕ)
    (c : T.X₃.X q) (hc : T.X₃.d q (q+1) c = 0) (b : T.X₂.X q) (hb : T.g.f q b = c)
    (a : T.X₁.X (q+1)) (ha : T.f.f (q+1) a = T.X₂.d q (q+1) b)
    (hz : T.X₁.d (q+1) (q+2) a = 0) :
    hB.δ q (q+1) rfl (homologyMap p.τ₃ q (cocycleClass T.X₃ q c hc)) =
      homologyMap p.τ₁ (q+1) (cocycleClass T.X₁ (q+1) a hz) := by
  have hc' : B.X₃.d q (q+1) (p.τ₃.f q c) = 0 := by
    rw [← AddCommGrpCat.comp_apply,p.τ₃.comm,AddCommGrpCat.comp_apply,hc,map_zero]
  have hb' : B.g.f q (p.τ₂.f q b) = p.τ₃.f q c := by
    exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom p.comm₂₃ q) b).trans
      (congrArg (p.τ₃.f q) hb)
  have ha' : B.f.f (q+1) (p.τ₁.f (q+1) a) = B.X₂.d q (q+1) (p.τ₂.f q b) := by
    exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom p.comm₁₂ (q+1)) a).trans
      ((congrArg (p.τ₂.f (q+1)) ha).trans (ConcreteCategory.congr_hom (p.τ₂.comm q (q+1)) b).symm)
  have hz' := hB.d_eq_zero_of_f_eq_d_apply q (q+1) (p.τ₂.f q b) (p.τ₁.f (q+1) a) ha' (q+2)
  rw [rep_map q _ _ _ hc',rep_map (q+1) _ _ _ hz']
  exact hB.δ_apply q (q+1) rfl _ hc' _ hb' _ ha' (q+2) (by simp)

end ANNS.ChapterII.ResolutionRow
