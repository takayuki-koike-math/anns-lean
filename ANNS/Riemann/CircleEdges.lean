module

public import ANNS.Riemann.BoundaryPartition
public import ANNS.Riemann.DrawingCuts
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# A common finite set of marks on a disc boundary

The two opposite points at angles zero and π are sufficient seed marks.
For any finite enlargement, cut the angle interval at all lifts of marks.
The endpoints −π and π are allowed to represent the same boundary point,
while each individual closed subinterval parametrizes an embedded arc.
-/

public section
noncomputable section

namespace ANNS.Riemann

open Set Metric
open scoped Real

variable {X : Type*} [TopologicalSpace X] {V M : Set X} {a b : ℝ}

/-- Affinely reparametrize an injective segment between consecutive marks. -/
private theorem marked_image_Icc {τ : ℝ → X} (hc : Continuous τ) (hab : a < b)
    (hi : InjOn τ (Icc a b)) (ha : τ a ∈ M) (hb : τ b ∈ M)
    (hgap : ∀ t ∈ Ioo a b, τ t ∉ M) : IsMarkedArc M (τ '' Icc a b) := by
  let f : unitInterval → ℝ := fun t => a + t.val * (b - a)
  have hd := sub_pos.mpr hab
  have h0 : f 0 = a := by
    change a + 0 * (b - a) = a
    rw [zero_mul, add_zero]
  have h1 : f 1 = b := by
    change a + 1 * (b - a) = b
    rw [one_mul, add_sub_cancel]
  have hf : ∀ t, f t ∈ Icc a b := by
    intro t
    refine ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 hd.le), ?_⟩
    have he := mul_le_mul_of_nonneg_right t.property.2 hd.le
    rw [one_mul] at he
    exact le_sub_iff_add_le'.mp he
  have hfi : Function.Injective f :=
    fun _ _ he => Subtype.ext (mul_right_cancel₀ hd.ne' (add_left_cancel he))
  have hr : range f = Icc a b := by
    ext t
    constructor
    · rintro ⟨u, rfl⟩
      exact hf u
    · intro ht
      have hm : (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le, (div_le_iff₀ hd).mpr ?_⟩
        rw [one_mul]
        exact sub_le_sub_right ht.2 _
      refine ⟨⟨_, hm⟩, ?_⟩
      change a + (t - a) / (b - a) * (b - a) = t
      rw [div_mul_cancel₀ _ hd.ne', add_sub_cancel]
  refine ⟨τ ∘ f, hc.comp (by unfold f; fun_prop), ?_, ?_, ?_⟩
  · exact fun t u he => hfi (hi (hf t) (hf u) he)
  · rw [range_comp, hr]
  · intro t
    change τ (f t) ∈ M ↔ _
    constructor
    · intro hm
      rcases (hf t).1.eq_or_lt with he | hl
      · exact .inl (hfi (he.symm.trans h0.symm))
      rcases (hf t).2.eq_or_lt with he | hu
      · exact .inr (hfi (he.trans h1.symm))
      exact (hgap _ ⟨hl, hu⟩ hm).elim
    · rintro (rfl | rfl)
      · rwa [h0]
      · rwa [h1]

/-- Lift the ordinary angular coordinate along the homeomorphism of the
closed disc. Only equality of angles at distance less than a full turn is used. -/
private theorem boundary_angle (h : IsDiscDomain V) :
    ∃ τ : ℝ → X, Continuous τ ∧ τ '' Icc (-π) π = frontier V ∧
      ∀ s t, |s - t| < 2 * π → τ s = τ t → s = t := by
  obtain ⟨ho, _, e, he⟩ := h
  let u : ℝ → closedBall (0 : ℂ) 1 := fun t =>
    ⟨circleMap 0 1 t, circleMap_mem_closedBall 0 zero_le_one t⟩
  have hu : Continuous u := by
    apply Continuous.subtype_mk
    unfold circleMap
    fun_prop
  refine ⟨fun t => (e (u t)).val, continuous_subtypeVal.comp (e.continuous.comp hu), ?_, ?_⟩
  · rw [ho.frontier_eq]
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact ⟨(e (u t)).property, fun hm => circleMap_notMem_ball 0 1 t ((he _).mp hm)⟩
    · intro hx
      obtain ⟨z, hz⟩ := e.surjective ⟨x, hx.1⟩
      have hzn : z.val ∉ ball (0 : ℂ) 1 := by
        intro hm
        have hxV := (he z).mpr hm
        rw [hz] at hxV
        exact hx.2 hxV
      have hn : ‖z.val‖ = 1 := by
        rw [← dist_zero_right]
        exact le_antisymm (mem_closedBall.mp z.property)
          (le_of_not_gt fun ht => hzn (mem_ball.mpr ht))
      have hu' : u z.val.arg = z := by
        apply Subtype.ext
        change circleMap 0 1 z.val.arg = z.val
        rw [circleMap_zero]
        simpa only [hn] using Complex.norm_mul_exp_arg_mul_I z.val
      refine ⟨z.val.arg, ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩
      exact congrArg Subtype.val ((congrArg e hu').trans hz)
  · intro s t hd heq
    have heq' : u s = u t := e.injective (Subtype.ext heq)
    exact eq_of_circleMap_eq (c := 0) (R := 1) one_ne_zero hd (congrArg Subtype.val heq')

/-- Any finite global set of marks containing two initial boundary values
induces a subdivision into embedded closed arcs meeting only at marks. -/
theorem IsDiscDomain.exists_boundary_partition (h : IsDiscDomain V) :
    ∃ seed : Set X, seed.Finite ∧ ∀ M : Set X, M.Finite → seed ⊆ M →
      ∃ B : Set (Set X), BoundaryPartition V M B := by
  obtain ⟨τ, hc, hcircle, hinj⟩ := boundary_angle h
  let seed : Set X := insert (τ (-π)) (insert (τ 0) {τ π})
  refine ⟨seed, ((finite_singleton _).insert _).insert _, ?_⟩
  intro M hM hseed
  let T := {t ∈ Icc (-π) π | τ t ∈ M}
  have hp := Real.pi_pos
  have hπ : -π < π := (neg_lt_zero.mpr hp).trans hp
  have hl : -π ∈ T := ⟨left_mem_Icc.mpr hπ.le, hseed (.inl rfl)⟩
  have hr : π ∈ T := ⟨right_mem_Icc.mpr hπ.le, hseed (.inr (.inr rfl))⟩
  have hz : (0 : ℝ) ∈ T := ⟨⟨neg_nonpos.mpr hp.le, hp.le⟩, hseed (.inr (.inl rfl))⟩
  have hT : T.Finite := by
    have hfin : (T ∩ Iio π).Finite := by
      apply Set.Finite.of_finite_image (f := τ)
      · exact hM.subset (by rintro _ ⟨s, hs, rfl⟩; exact hs.1.2)
      · intro s hs t ht he
        exact hinj s t (abs_lt.mpr (by constructor <;> linarith
          [hs.1.1.1, ht.1.1.1, show s < π from hs.2, show t < π from ht.2])) he
    apply (hfin.insert π).subset
    intro t ht
    exact ht.1.2.eq_or_lt.imp_right fun hlt => ⟨ht, hlt⟩
  let I := {p : ℝ × ℝ | Consecutive T p.1 p.2}
  let edge : ℝ × ℝ → Set X := fun p => τ '' Icc p.1 p.2
  have hsub {p : ℝ × ℝ} (hi : p ∈ I) : Icc p.1 p.2 ⊆ Icc (-π) π :=
    Icc_subset_Icc hi.left_mem.1.1 hi.right_mem.1.2
  refine ⟨edge '' I, (Consecutive.finite hT).image edge, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hi, rfl⟩
    have hlen : p.2 - p.1 < 2 * π := by
      by_contra! hlen
      have hm : (0 : ℝ) ∈ Ioo p.1 p.2 := by
        constructor <;> linarith [hi.left_mem.1.1, hi.right_mem.1.2]
      exact hi.gap 0 hm hz
    refine marked_image_Icc hc hi.lt ?_ hi.left_mem.2 hi.right_mem.2 ?_
    · intro s hs t ht
      exact hinj s t (abs_lt.mpr (by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]))
    · intro t ht htM
      exact hi.gap t ht ⟨hsub hi (Ioo_subset_Icc_self ht), htM⟩
  · rw [← hcircle]
    ext z
    constructor
    · intro hm
      obtain ⟨_, ⟨p, hi, rfl⟩, t, ht, rfl⟩ := mem_sUnion.mp hm
      exact ⟨t, hsub hi ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨a, b, hab, _, ht'⟩ := Consecutive.cover_Icc_between hT hl hr hπ ht
      exact mem_sUnion.mpr ⟨_, ⟨(a, b), hab, rfl⟩, t, ht', rfl⟩
  · rintro _ ⟨p, hi, rfl⟩ _ ⟨q, hj, rfl⟩ hne z ⟨⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩
    have hs' := hsub hi hs
    have ht' := hsub hj ht
    rcases hs'.1.eq_or_lt with hleft | hleft
    · rw [← hleft]
      exact hl.2
    rcases hs'.2.eq_or_lt with hright | hright
    · rw [hright]
      exact hr.2
    have hst : t = s := hinj t s (abs_lt.mpr (by constructor <;> linarith [ht'.1, ht'.2])) he
    subst t
    have hpq : (p.1, p.2) ≠ (q.1, q.2) := fun e => hne (congrArg edge e)
    rcases hi.inter_endpoint hj hpq hs ht with hright' | hleft'
    · rw [hright'.1]
      exact hi.right_mem.2
    · rw [hleft'.1]
      exact hi.left_mem.2

end ANNS.Riemann
