module

public import ANNS.ChapterIII.SharedSimplices

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation X ι} {U : Triangulation Y κ} {f : Y → X} {B : Set ι}

/-- The embedded image is a full subcomplex. The prescribed refinement
may change both its open simplices and its barycentric parametrizations. -/
structure Replacement (T : Triangulation X ι) (U : Triangulation Y κ) (f : Y → X)
    (B : Set ι) : Prop where
  cont : Continuous f
  inj : Injective f
  full : ∀ x, x ∈ range f ↔ ∀ i, i ∉ B → (T.homeomorph x).val i = 0
  refines : ∀ {x y}, Shared U x y → Shared T (f x) (f y)

def part (B : Set ι) (u : ι → ℝ) (i : ι) : ℝ := if i ∈ B then u i else 0

def Lower (T : Triangulation X ι) (U : Triangulation Y κ) (f : Y → X)
    (u : ι → ℝ) (w : κ → ℝ) : Prop :=
  (u = 0 ∧ w = 0) ∨ ∃ (a : ℝ) (y : Y), 0 < a ∧
    u = a • (T.homeomorph (f y)).val ∧ w = a • (U.homeomorph y).val

structure Matches (T : Triangulation X ι) (U : Triangulation Y κ) (f : Y → X)
    (B : Set ι) (x : X) (w : κ ⊕ ι → ℝ) : Prop where
  upper : ∀ i, w (.inr i) = if i ∈ B then 0 else (T.homeomorph x).val i
  lower : Lower T U f (part B (T.homeomorph x).val) (w ∘ Sum.inl)

theorem weight_ne {a : ℝ} (ha : 0 < a) (x : X) :
    a • (T.homeomorph x).val ≠ 0 := by
  obtain ⟨s,_,hs⟩ := exists_face (T.homeomorph x).property
  obtain ⟨i,hi⟩ := hs.nonempty
  exact fun e => (mul_pos ha (hs.2 _ hi)).ne' (congrFun e i)

theorem weight_inj {a b : ℝ} {x y : X} (ha : 0 < a)
    (he : a • (T.homeomorph x).val = b • (T.homeomorph y).val) :
    a = b ∧ x = y := by
  obtain ⟨s,_,hs⟩ := (T.homeomorph x).property
  obtain ⟨t,_,ht⟩ := (T.homeomorph y).property
  have hx := closedFace_mono (show s ⊆ s ∪ t from Finset.subset_union_left) hs
  have hy := closedFace_mono (show t ⊆ s ∪ t from Finset.subset_union_right) ht
  have h := congrArg (fun w : ι → ℝ => ∑ i ∈ s ∪ t, w i) he
  simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hx.2.2,hy.2.2,mul_one] at h
  refine ⟨h,T.homeomorph.injective (Subtype.ext ?_)⟩
  subst b
  funext i
  exact mul_left_cancel₀ ha.ne' (congrFun he i)

variable {u v : ι → ℝ} {w z : κ → ℝ}

theorem Lower.eq_iff (h : Replacement T U f B) (hx : Lower T U f u w)
    (hy : Lower T U f v z) : u = v ↔ w = z := by
  rcases hx with ⟨rfl,rfl⟩|⟨a,x,ha,rfl,rfl⟩ <;>
    rcases hy with ⟨rfl,rfl⟩|⟨b,y,hb,rfl,rfl⟩
  · exact iff_of_true rfl rfl
  · exact iff_of_false (Ne.symm (weight_ne hb _)) (Ne.symm (weight_ne hb _))
  · exact iff_of_false (weight_ne ha _) (weight_ne ha _)
  constructor
  · intro e
    obtain ⟨rfl,he⟩ := weight_inj ha e
    rw [h.inj he]
  intro e
  obtain ⟨rfl,rfl⟩ := weight_inj ha e
  rfl

def SameZeros {ι : Type} (u v : ι → ℝ) : Prop := ∀ i, u i = 0 ↔ v i = 0

theorem shared_zeros {x y : X} :
    Shared T x y ↔ SameZeros (T.homeomorph x).val (T.homeomorph y).val := by
  obtain ⟨s,_,hs⟩ := exists_face (T.homeomorph x).property
  obtain ⟨t,_,ht⟩ := exists_face (T.homeomorph y).property
  constructor
  · rintro ⟨r,hx,hy⟩ i
    by_cases hi : i ∈ r
    · exact iff_of_false (hx.2 i hi).ne' (hy.2 i hi).ne'
    exact iff_of_true (hx.1.2.1 _ hi) (hy.1.2.1 _ hi)
  intro e
  have h : s = t := by
    ext i
    exact ⟨fun hi => by_contra fun hn => (hs.2 _ hi).ne' ((e i).mpr (ht.1.2.1 i hn)),
      fun hi => by_contra fun hn => (ht.2 _ hi).ne' ((e i).mp (hs.1.2.1 i hn))⟩
  exact ⟨s,hs,h.symm ▸ ht⟩

theorem Lower.zeros (h : Replacement T U f B) (hx : Lower T U f u w)
    (hy : Lower T U f v z) (e : SameZeros w z) : SameZeros u v := by
  rcases hx with ⟨rfl,rfl⟩|⟨a,x,ha,rfl,rfl⟩ <;>
    rcases hy with ⟨rfl,rfl⟩|⟨b,y,hb,rfl,rfl⟩
  · exact fun _ => Iff.rfl
  · exact (weight_ne (T := U) hb y (funext fun i => (e i).mp rfl)).elim
  · exact (weight_ne (T := U) ha x (funext fun i => (e i).mpr rfl)).elim
  have hs : Shared U x y := shared_zeros.mpr (fun i => by
    simpa only [Pi.smul_apply,smul_eq_mul,mul_eq_zero,ha.ne',hb.ne',false_or] using e i)
  intro i
  simpa only [Pi.smul_apply,smul_eq_mul,mul_eq_zero,ha.ne',hb.ne',false_or] using
    shared_zeros.mp (h.refines hs) i

variable {x y : X} {p q : κ ⊕ ι → ℝ}

theorem Matches.eq_iff (h : Replacement T U f B) (hp : Matches T U f B x p)
    (hq : Matches T U f B y q) : x = y ↔ p = q := by
  have e := Lower.eq_iff h hp.lower hq.lower
  constructor
  · intro hxy
    subst y
    funext i
    cases i with
    | inl i => exact congrFun (e.mp rfl) i
    | inr i => rw [hp.upper,hq.upper]
  intro hpq
  subst q
  apply T.homeomorph.injective
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ B
  · simpa only [part,ite_eq_left hi] using congrFun (e.mpr rfl) i
  simpa only [ite_eq_right hi] using (hp.upper i).symm.trans (hq.upper i)

theorem Matches.shared (h : Replacement T U f B) (hp : Matches T U f B x p)
    (hq : Matches T U f B y q) (e : SameZeros p q) : Shared T x y := by
  apply shared_zeros.mpr
  intro i
  by_cases hi : i ∈ B
  · simpa only [part,ite_eq_left hi] using Lower.zeros h hp.lower hq.lower
      (fun j => e (.inl j)) i
  simpa only [hp.upper,hq.upper,ite_eq_right hi] using e (.inr i)

end ANNS.ChapterIII.Triangulations.WeierstrassLift.Relative
