module

public import Oka.NullVanishing

/-! Adding a finite family of nilpotent generators gives the full ideal of an analytic subset in a thickening. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Nullstellensatz
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {J : Type} [Fintype J]
variable (D : Thickening S B) (b : Atlas B)
variable {Z : Set Y} {I : Type} [Fintype I]

theorem generate (s : I → Sec (sheaf D Z) U)
    (hs : Generates (B.vanishingIdeal Z) (fun j => down D (s j)))
    (t : J → Sec (sheaf D Z) U)
    (ht : ∀ {V : Opens Y} (k : V ≤ U) (r : Coeff S V), D.map V r = 0 →
      ∀ y ∈ V, ∃ (T : Opens Y) (l : T ≤ V), y ∈ T ∧ ∃ c : J → Coeff S T,
        (∑ j, c j * ρ S (l.trans k) (t j).val) = ρ S l r) :
    Generates (sheaf D Z) (Sum.elim s t) := by
  intro W i v p hp
  obtain ⟨V,k,hv,a,e⟩ := expand_mod D s hs i v hp
  obtain ⟨T,l,hl,c,hc⟩ := ht (k.trans i) _ e p hv
  let d : I ⊕ J → Coeff S T := Sum.elim (fun j => ρ S l (a j)) c
  refine ⟨T,l.trans k,hl,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨d,?_⟩⟩
  apply Subtype.ext
  change (∑ j, d j • rst (sheaf D Z) ((l.trans k).trans i) (Sum.elim s t j)).val = _
  rw [Submodule.coe_sum]
  change (∑ j, d j * ρ S ((l.trans k).trans i) (Sum.elim s t j).val) = ρ S (l.trans k) v.val
  rw [Fintype.sum_sum_type]
  simp only [d,Sum.elim_inl,Sum.elim_inr]
  simp only [map_sub,map_sum,map_mul,Transfer.rr] at hc
  rw [hc,add_sub_cancel]

include b in
theorem finite (hz : AnalyticSubset B Z) : (sheaf D Z).IsFiniteType := by
  apply finite_of
  intro p
  obtain ⟨P,hp,I,fi,s,hs⟩ := generating (b.ideal_finite hz) p
  obtain ⟨V,i,hv,v,h⟩ := lift_generators D s hp
  obtain ⟨W,hw,J,fj,a,ha,k⟩ := D.finite p
  let U := V ⊓ W
  have l : U ≤ V := inf_le_left
  have m : U ≤ W := inf_le_right
  let u (j) := rst (sheaf D Z) l (v j)
  have hu : Generates (B.vanishingIdeal Z) (fun j => down D (u j)) := by
    have e (j) : down D (u j) = rst _ l (rst _ i (s j)) := by
      rw [← h j]
      exact Subtype.ext (D.map_res l _)
    simp only [e]
    intro T n
    exact Generates.cut (hs.cut i) l n
  have ha' (j) : B.vanishes Z (D.map U (ρ S m (a j))) := by
    rw [D.map_res,show D.map _ (a j) = 0 from ha j,map_zero]
    exact fun _ _ => map_zero _
  let t (j) : Sec (sheaf D Z) U := ⟨ρ S m (a j),ha' j⟩
  refine ⟨U,⟨hv,hw⟩,I ⊕ J,inferInstance,Sum.elim u t,generate D u hu t ?_⟩
  intro T n r hr y hy
  obtain ⟨L,o,hy',c,hc⟩ := k (n.trans m) r hr y hy
  refine ⟨L,o,hy',c,?_⟩
  change (∑ j, c j * ρ S (o.trans n) (ρ S m (a j))) = _
  simpa only [Transfer.rr] using hc

include b in
theorem coherent (hs : Coherent S (SheafOfModules.unit S)) (hz : AnalyticSubset B Z) :
    Coherent S (sheaf D Z) :=
  coherent_of_mono S (vanishing D Z).ι (finite D b hz) hs
end Oka.Grauert.Nullstellensatz

