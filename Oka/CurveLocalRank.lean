module

public import Oka.TopFibreVariation
public import Oka.CurveGrowth

/-! Identification with the parameter filtration and its dimension on an open coordinate curve. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Curve ComplexStalk StalkRing StalkModule
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable (d : Coordinate B) (N : SheafOfModules.{0} B.R) (p : Y)


theorem principal :
    let _ := StalkRing.ring (unthick B) p
    maximal (unthick B) p = Ideal.span {StalkRing.global B.R p (d.parameter p)} := by
  let _ := StalkRing.ring (unthick B) p
  dsimp only
  apply le_antisymm
  · intro z hz
    obtain ⟨V,_,hv,a,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
    rw [mem_maximal,eval_germ] at hz
    change B.ev ⟨p,hv⟩ a = 0 at hz
    obtain ⟨W,i,hw,b,hb⟩ := d.divide hv a
    rw [hz,map_zero,map_zero,sub_zero] at hb
    apply Ideal.mem_span_singleton.mpr
    exact ⟨StalkRing.germ B.R hw b,by
      rw [← StalkRing.restrict B.R i hw,hb,map_mul,StalkRing.restrict]⟩
  · apply Ideal.span_le.mpr
    rintro _ (rfl : _ = _)
    exact (mem_maximal _ _).mpr (by rw [eval_global]; exact d.value_zero p)

theorem filtration (n : ℕ) :
    powers (unthick B) d.atlas.scalars N p n = (mult d N p ^ n).range := by
  let _ := StalkRing.ring (unthick B) p
  let _ := structureAt d.atlas.scalars N p
  have h : maximal (unthick B) p = Ideal.span {StalkRing.global B.R p (d.parameter p)} :=
    principal d p
  ext x
  change x ∈ maximal (unthick B) p ^ n •
    (⊤ : Submodule (stalk B.R p) (G d.atlas.scalars N p)) ↔ _
  rw [h,Ideal.span_singleton_pow,← map_pow,Adic.mem_singleton_smul,← mult_pow]
  exact exists_congr fun y => by
    change act _ y = x ↔ _
    rw [global_act d.atlas.scalars N p (unthick B)]

theorem curve_length (n : ℕ) :
    lengthAt (unthick B) d.atlas.scalars N p n = powerSize d N p n := by
  unfold lengthAt jet
  rw [filtration]

theorem curve_size :
    size (unthick B) d.atlas.scalars N p = Curve.size d N p := by
  rw [← first,curve_length,powerSize,pow_one]


open Presentation

theorem curve_ringLength (n : ℕ) :
    ringLength (unthick B) d.atlas.scalars p n = n := by
  have h : FreeNear (tuples B.R Unit) p (Fintype.card Unit) :=
    ⟨⊤,trivial,Unit,inferInstance,rfl,⟨trivialization _ (show Frame (standard B Unit)
      from standard_frame)⟩⟩
  have e := length_eq (unthick B) d.atlas.scalars _ p d.atlas rfl h n
  rw [curve_length,(tuple_growth (I := Unit) d p n).2,Fintype.card_unit,mul_one,one_mul] at e
  exact e.symm

end Oka.Grauert.LocalRank
