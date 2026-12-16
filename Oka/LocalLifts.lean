module

public import Oka.Region

/-! Splitting a kernel on two pieces gives lifts of sections near every compact brick. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W : Opens D} {F : AbSheaf D}


def Splittable (R : Axes V) (F : AbSheaf D) : Prop :=
  ∀ {A B : Set V}, Brick R A → Brick R B → Brick R (A ∪ B) → Splits A B →
    ∀ {U W : Opens D}, A ⊆ region U → B ⊆ region W →
    ∀ s : ASec F (U ⊓ W), ∃ P Q : Opens D, A ⊆ region P ∧ B ⊆ region Q ∧
      ∃ i : P ≤ U, ∃ j : Q ≤ W, ∃ u : ASec F P, ∃ v : ASec F Q,
        rr F (inf_le_inf i j) s = rr F inf_le_left u - rr F inf_le_right v

variable {S : ShortComplex (AbSheaf D)}

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem aa_exact (hS : S.ShortExact) (s : ASec S.X₂ U) (h : aa S.g U s = 0) :
    ∃ t : ASec S.X₁ U, aa S.f U t = s :=
  TopCat.Sheaf.sections_exact_of_left_exact hS.exact hS.mono_f s h

def LiftNear (S : ShortComplex (AbSheaf D)) {U : Opens D} (s : ASec S.X₃ U) (K : Set V) :=
  ∃ W : Opens D, K ⊆ region W ∧ ∃ i : W ≤ U, ∃ t : ASec S.X₂ W, aa S.g W t = rr S.X₃ i s

omit [FiniteDimensional ℂ V] in
theorem lift_join (hS : S.ShortExact) (hf : Splittable R S.X₁) (s : ASec S.X₃ U)
    (ha : Brick R A) (hb : Brick R B) (hab : Brick R (A ∪ B)) (h : Splits A B)
    (hu : LiftNear S s A) (hw : LiftNear S s B) : LiftNear S s (A ∪ B) := by
  obtain ⟨Y,ay,i,u,hu⟩ := hu
  obtain ⟨Z,bz,j,v,hv⟩ := hw
  obtain ⟨d,hd⟩ := aa_exact hS
    (rr S.X₂ (inf_le_left (a := Y) (b := Z)) u - rr S.X₂ inf_le_right v) (by
      rw [map_sub,← rr_aa,← rr_aa,hu,hv,rr_rr,rr_rr,sub_self])
  obtain ⟨P,Q,ap,bq,k,l,b,c,he⟩ := hf ha hb hab h ay bz d
  have hh := congrArg (rr S.X₂ (inf_le_inf k l)) hd
  rw [rr_aa,he,map_sub,← rr_aa,← rr_aa,map_sub,rr_rr,rr_rr] at hh
  obtain ⟨w,hp,hq⟩ := glue_two S.X₂ (rr S.X₂ k u - aa S.f P b)
    (rr S.X₂ l v - aa S.f Q c) (by
      rw [map_sub,map_sub,rr_rr,rr_rr]
      exact sub_eq_sub_iff_sub_eq_sub.mp hh.symm)
  refine ⟨P ⊔ Q,by rw [region_sup]; exact union_subset_union ap bq,
    sup_le (k.trans i) (l.trans j),w,eq_two S.X₃ _ _ ?_ ?_⟩
  · rw [rr_aa,hp,map_sub,aa_zero,sub_zero,← rr_aa,hu,rr_rr,rr_rr]
  · rw [rr_aa,hq,map_sub,aa_zero,sub_zero,← rr_aa,hv,rr_rr,rr_rr]

theorem lift_near (hS : S.ShortExact) (hf : Splittable R S.X₁) (s : ASec S.X₃ U)
    (hK : Brick R K) (hk : K ⊆ region U) : LiftNear S s K := by
  apply hK.induct (LiftNear S s)
  · intro A ha he
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · refine ⟨⊥,empty_subset _,bot_le,0,?_⟩
      exact rr_eq S.X₃ (fun _ : Empty => ⊥) (fun _ => bot_le)
        (by intro y hy; exact False.elim hy) _ _ (by intro e; cases e)
    · obtain ⟨p,hp,rfl⟩ := hk (ha hx)
      obtain ⟨W,i,hW,t,ht⟩ := aa_lift S.g hS.epi_g s p hp
      refine ⟨W,?_,i,t,ht⟩
      intro y hy
      rw [he hy hx]
      exact mem_region.mpr hW
  · rintro A _ _ ⟨W,hw,hW,t,ht⟩
    exact ⟨region W,region_open W,hw,fun _ h => ⟨W,h,hW,t,ht⟩⟩
  · exact fun _ _ _ _ => lift_join hS hf s

end Oka.Cartan
