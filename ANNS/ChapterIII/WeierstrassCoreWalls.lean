module

public import ANNS.ChapterIII.WeierstrassFinitePatch
public import ANNS.ChapterIII.WeierstrassMove
public import ANNS.ChapterIII.WeierstrassInterpolate

/-! # Finite local coordinates for stacks of continuous graphs

On a finite patch of the barycentric subdivision, each height is
replaced by the affine function with the prescribed vertex values.
The new graphs have exactly the same incidences. Linear sign tests
for the base coordinates, their sum and the graphs suffice.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Topology ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X ι : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}

def level (s : Finset ι) (G : ι → ℝ) : (↥s → ℝ) →L[ℝ] ℝ :=
  ∑ j : ↥s, G j.val • ContinuousLinearMap.proj j

theorem level_apply (s : Finset ι) (G : ι → ℝ) (w : ↥s → ℝ) :
    level s G w = ∑ j : ↥s, G j.val * w j := by
  simp [level]

theorem level_mono {G : Fin n → ι → ℝ} (hG : ∀ j, Monotone (fun i => G i j))
    (s : Finset ι) (w : ↥s → ℝ) (hw : ∀ j, 0 ≤ w j) :
    Monotone (fun i => level s (G i) w) := by
  intro i k hik
  simp only [level_apply]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hG j.val hik) (hw j)

theorem level_eq {G : Fin n → ι → ℝ} (hG : ∀ j, Monotone (fun i => G i j))
    (s : Finset ι) (w : ↥s → ℝ) (hw : ∀ j, 0 ≤ w j) (i k : Fin n) :
    level s (G i) w = level s (G k) w ↔
      ∀ j : ↥s, 0 < w j → G i j.val = G k j.val := by
  have step (i k : Fin n) (hik : i ≤ k) (j : ↥s) (hj : 0 < w j)
      (hne : G i j.val ≠ G k j.val) : level s (G i) w < level s (G k) w := by
    rw [level_apply,level_apply]
    exact Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_right (hG u.val hik) (hw u))
      ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_right (lt_of_le_of_ne (hG _ hik) hne) hj⟩
  constructor
  · intro e j hj
    by_contra hn
    rcases le_total i k with h | h
    · exact (step i k h j hj hn).ne e
    exact (step k i h j hj (Ne.symm hn)).ne e.symm
  intro he
  rw [level_apply,level_apply]
  apply Finset.sum_congr rfl
  intro j _
  rcases (hw j).eq_or_lt with h | h
  · simp [← h]
  rw [he j h]

def tests (s : Finset ι) (G : Fin n → ι → ℝ) :
    Option (↥s ⊕ Fin n) → ((↥s → ℝ) × ℝ) →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ (↥s → ℝ) ℝ
  let q := ContinuousLinearMap.snd ℝ (↥s → ℝ) ℝ
  fun t => match t with
    | none => (level s (fun _ => 1)).comp p
    | some (.inl i) => (ContinuousLinearMap.proj i).comp p
    | some (.inr j) => q - (level s (G j)).comp p

def offsets (s : Finset ι) (n : ℕ) : Option (↥s ⊕ Fin n) → ℝ
  | none => -1
  | some _ => 0

def placeCore (T : Triangulation X ι) (s : Finset ι) (p : ↥(core T s) × ℝ) :
    (↥s → ℝ) × ℝ := (coords T s p.1.val,p.2)

theorem pos_tests {s : Finset ι} {G : Fin n → ι → ℝ} {p q : (↥s → ℝ) × ℝ}
    (h : SameSigns (tests s G) (offsets s n) p q) (i : ↥s) :
    (0 < p.1 i ↔ 0 < q.1 i) ∧ (p.1 i < 0 ↔ q.1 i < 0) := by
  have he := h (some (.inl i))
  change (0 < p.1 i + 0 ↔ 0 < q.1 i + 0) ∧ (p.1 i + 0 < 0 ↔ q.1 i + 0 < 0) at he
  simpa only [add_zero] using he

omit [T2Space X] in
theorem place_mem {T : Triangulation X ι} {s : Finset ι} {G : Fin n → ι → ℝ}
    {p : ↥(core T s) × ℝ} {q : (↥s → ℝ) × ℝ}
    (h : SameSigns (tests s G) (offsets s n) (placeCore T s p) q) :
    q ∈ range (placeCore T s) := by
  have he := h.zero none
  change level s (fun _ => 1) (coords T s p.1.val) + -1 = 0 ↔
    level s (fun _ => 1) q.1 + -1 = 0 at he
  simp only [level_apply,one_mul,core_sum T s p.1] at he
  have hsum : ∑ i, q.1 i = 1 := by linarith [he.mp (by norm_num)]
  obtain ⟨x,hx⟩ := core_range T s p.1 q.1 hsum (fun i => (pos_tests h i).1)
    (fun i => le_of_not_gt fun hh => not_lt_of_ge (core_nonneg T s p.1 i)
      ((pos_tests h i).2.mpr hh))
  exact ⟨(x,q.2),Prod.ext hx rfl⟩

theorem graph_test {s : Finset ι} {G : Fin n → ι → ℝ} {p q : (↥s → ℝ) × ℝ}
    (h : SameSigns (tests s G) (offsets s n) p q) (i : Fin n) :
    p.2 = level s (G i) p.1 ↔ q.2 = level s (G i) q.1 := by
  have he := h.zero (some (.inr i))
  change p.2 - level s (G i) p.1 + 0 = 0 ↔ q.2 - level s (G i) q.1 + 0 = 0 at he
  simpa only [add_zero,sub_eq_zero] using he

/- A closed patch and its full vertical cylinder sit in finite dimensional
real coordinate space. No bound on the number of patches is needed. -/
omit [T2Space X] in
theorem affine_core (T : Triangulation X ι) (s : Finset ι) (G : Fin n → ι → ℝ) :
    ∃ κ : Type, ∃ U : Triangulation (↥(core T s) × ℝ) κ,
      ∀ {p q}, Shared U p q → Shared T p.1.val q.1.val ∧
        ∀ i, p.2 = level s (G i) (coords T s p.1.val) →
          q.2 = level s (G i) (coords T s q.1.val) := by
  have hc : IsClosedEmbedding (placeCore T s) :=
    (core_embedding T s).prodMap (Homeomorph.refl ℝ).isClosedEmbedding
  obtain ⟨κ,P,hP⟩ := affine_signs (f := tests s G) (b := offsets s n)
    (locallyFinite_of_finite _)
  have hr : OnFaces P (range (placeCore T s)) := by
    refine ⟨hc.isClosed_range,?_⟩
    rintro u v huv ⟨p,rfl⟩
    exact place_mem (hP huv)
  obtain ⟨U,hu⟩ := hr.embedded_cells hc.isEmbedding
  refine ⟨κ,U,?_⟩
  intro p q h
  have hv := hP (hu h)
  exact ⟨core_shared _ _ (fun i => (pos_tests hv i).1),fun i => (graph_test hv i).mp⟩

omit [T2Space X] in
theorem core_stack (T : Triangulation X ι) (s : Finset ι)
    {g : Fin n → X → ℝ} (hg : ∀ i, Continuous (g i))
    (mg : ∀ x, Monotone (fun i => g i x)) (G : Fin n → ι → ℝ)
    (hG : ∀ j, Monotone (fun i => G i j))
    (he : ∀ x i k, g i x = g k x ↔ ∀ j, 0 < (T.homeomorph x).val j → G i j = G k j) :
    ∃ κ : Type, ∃ U : Triangulation (↥(core T s) × ℝ) κ,
      ∀ {p q}, Shared U p q → Shared T p.1.val q.1.val ∧
        ∀ i, p.2 = g i p.1.val → q.2 = g i q.1.val := by
  let H (i : Fin n) (x : core T s) := level s (G i) (coords T s x.val)
  have hh (i : Fin n) : Continuous (H i) :=
    (level s (G i)).continuous.comp (core_embedding T s).continuous
  have hm (x : core T s) : Monotone (fun i => H i x) :=
    level_mono hG _ _ (core_nonneg T s x)
  have eq (x : core T s) (i k : Fin n) : g i x.val = g k x.val ↔ H i x = H k x := by
    rw [he]
    unfold H
    rw [level_eq hG s _ (core_nonneg T s x)]
    refine ⟨fun h j hj => h _ hj,?_⟩
    intro h j hj
    have hj' : j ∈ s := by_contra fun hn => hj.ne' (x.property j hn)
    exact h ⟨j,hj'⟩ hj
  obtain ⟨e,ee,ev⟩ := move_levels (g := fun i (x : core T s) => g i x.val)
    (fun i => (hg i).comp continuous_subtypeVal) hh (fun x => mg x.val) hm eq
  have test (p : ↥(core T s) × ℝ) (i : Fin n) :
      (e p).2 = H i (e p).1 ↔ p.2 = g i p.1.val := by
    rw [ee]
    constructor
    · intro hp
      have hxy : e p = (p.1,H i p.1) := Prod.ext (ee p) hp
      exact congrArg Prod.snd (e.injective (hxy.trans (ev p.1 i).symm))
    intro hp
    exact congrArg Prod.snd ((congrArg e (show p = (p.1,g i p.1.val) from Prod.ext rfl hp)).trans
      (ev p.1 i))
  obtain ⟨κ,P,hP⟩ := affine_core T s G
  refine ⟨κ,along e P,?_⟩
  intro p q hpq
  obtain ⟨hs,hv⟩ := hP (p := e p) (q := e q) hpq
  rw [ee,ee] at hs
  exact ⟨hs,fun i hi => (test q i).mp (hv i ((test p i).mpr hi))⟩

end ANNS.ChapterIII.Triangulations.WeierstrassLift
