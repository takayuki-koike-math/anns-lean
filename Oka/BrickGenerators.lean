module

public import Oka.GenerationAt
public import Oka.CompactLifts

/-! The compact generator and lifting theorems for coherent modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Cartan.Sec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open AnalyticSheaf Transfer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Opens V} {R : Axes V} {K A B : Set V} {U W T Y : Opens D}
variable {I J L : Type}
variable {M : Mod D}


variable {P : Sys M I Y}

omit [FiniteDimensional ℂ V] in
theorem collect_generators (hk : IsCompact K) (hy : K ⊆ region Y)
    (h : ∀ x ∈ K, GeneratedAt P K x) : Generated P K := by
  choose U i hu J fj g hg W k hw hs using fun x : K => h x x.property
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover (fun x => region (W x)) (fun _ => region_open _)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hw ⟨x,hx⟩⟩)
  let Z : Opens D := common Y (fun x : S => U x.val) ⊓ iSup (fun x : S => W x.val)
  have iz : Z ≤ Y := inf_le_left.trans inf_le_left
  have j (x : S) : Z ≤ U x.val := fun _ hp => mem_iInter.mp hp.1.2 x
  have hz : K ⊆ region Z := by
    intro p hp
    obtain ⟨x,hx,hw'⟩ := mem_iUnion₂.mp (hS hp)
    obtain ⟨q,hq,rfl⟩ := hy hp
    exact mem_region.mpr ⟨⟨hq,mem_iInter.mpr fun x => mem_region.mp (hu x.val hp)⟩,
      Opens.mem_iSup.mpr ⟨⟨x,hx⟩,mem_region.mp hw'⟩⟩
  let : ∀ x : S, Fintype (J x.val) := fun x => fj x.val
  let f : (Σ x : S, J x.val) → Vec M I Z := fun r => rest M (j r.1) (g r.1.val r.2)
  have hf : ∀ r, P.ok iz (f r) := fun r => P.restrict (hg _ _) _
  refine ⟨Z,iz,hz,_,inferInstance,f,hf,?_⟩
  intro T t s ht p hp
  obtain ⟨x,hx⟩ := Opens.mem_iSup.mp (t hp).2
  let Q := Z ⊓ W x.val
  have he : Spans P (inf_le_left.trans iz : Q ≤ Y) (cutRows inf_le_left f) := by
    apply ((hs x.val).restrict (inf_le_right (a := Z))).enlarge _
      (fun l => P.restrict (hf l) inf_le_left)
    intro l
    exact ⟨⟨x,l⟩,by simp only [cutRows,f,rest_rest]⟩
  let L := T ⊓ W x.val
  have a : L ≤ T := inf_le_left
  have b : L ≤ Q := inf_le_inf t le_rfl
  obtain ⟨B,c,hc,d,hd⟩ := he.2 b (rest M a s) (P.restrict ht a) p ⟨hp,hx⟩
  rw [cut_cut,rest_rest] at hd
  exact ⟨B,c.trans a,hc,d,hd⟩

omit [FiniteDimensional ℂ V] in
theorem matrix_reverse (h : MatrixSplits A B) : MatrixSplits B A := by
  intro I J _ _ N M F hn hm hf
  rw [inter_comm] at hn hm hf ⊢
  let f := fun i x => ∑ j, N i j x * F j x
  have ha : Hol (A ∩ B) f := by
    intro i x hx
    exact Second.analytic_sum _ (fun j y => N i j y * F j y)
      (fun j _ => (hn i j x hx).mul (hf j x hx))
  obtain ⟨G,H,w,v,hg,hh,hw,hv,he⟩ := h M N f hm hn ha
  refine ⟨fun i x => -H i x,fun j x => -G j x,fun i x => -v i x,fun j x => F j x - w j x,
    fun i => (hh i).neg,fun j => (hg j).neg,fun i => (hv i).neg,
    fun j => (hf j).sub (hw j),?_⟩
  intro x hx
  filter_upwards [he x hx] with y hy
  constructor
  · intro i
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [show H i y = _ from eq_sub_of_add_eq' (hy.2 i)]
    dsimp only [f]
    abel
  · intro j
    rw [hy.1 j]
    simp only [mul_neg,Finset.sum_neg_distrib]
    abel

theorem get_generators (hk : Brick R K)
    (ih : ∀ L, Brick R L → height L < height K → Lifts D L) :
    HasGenerators D K := by
  intro M hM I _ U hu P hP
  apply hk.patch (Generated P)
  · intro S hs he
    rcases S.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · refine ⟨⊥,bot_le,empty_subset _,Empty,inferInstance,fun _ => 0,fun e => e.elim,?_⟩
      intro W h _ _ p hp
      exact False.elim (h hp)
    obtain ⟨p,hp,rfl⟩ := hu (hs hx)
    rw [he.eq_singleton_of_mem hx]
    exact hP _ hp
  · rintro _ _ _ ⟨W,i,hw,hg⟩
    exact ⟨region W,region_open W,hw,fun _ h => ⟨W,i,h,hg⟩⟩
  · intro A hA B hB ha hb hab hm hl hga hgb
    apply collect_generators hab.compact ((union_subset hA hB).trans hu)
    rintro x (hx|hx)
    · exact generate_left (ih _ (ha.inter hb) hl) hM hm ha.compact hb.compact hga hgb x hx
    · rw [union_comm]
      exact generate_left (ih _ (hb.inter ha) (by rwa [inter_comm])) hM
        (matrix_reverse hm) hb.compact ha.compact hgb hga x hx

theorem on_brick (D : Opens V) (hk : Brick R K) :
    HasGenerators D K ∧ Lifts D K := by
  suffices ∀ n, ∀ L, Brick R L → height L = n → HasGenerators D L ∧ Lifts D L from
    this _ K hk rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hL he
    have hh (S) (hs : Brick R S) (hl : height S < height L) : Lifts D S :=
      (ih _ (hl.trans_eq he) S hs rfl).2
    have hg : HasGenerators D L := get_generators hL hh
    exact ⟨hg,lifts_of_generators hL hg hh⟩

end Oka.Cartan.Sec
