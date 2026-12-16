module

public import Oka.GrauertPerturbation
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Operator.Banach

/-! A compact-disk form of the finiteness argument. The ambient vector space
need not be normable. No topology is imposed on cohomology. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Disk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open scoped Pointwise
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
variable {X Y D K : Set E}


structure Body (X : Set E) : Prop where
  compact : IsCompact X
  convex : Convex ℝ X
  neg : ∀ x ∈ X, -x ∈ X
  zero : 0 ∈ X

omit [ContinuousSMul ℝ E] [T2Space E] in
theorem Body.add (h : Body X) (k : Body Y) : Body (X + Y) := by
  refine ⟨h.compact.add k.compact,h.convex.add k.convex,?_,
    ⟨0,h.zero,0,k.zero,zero_add _⟩⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨-x,h.neg _ hx,-y,k.neg _ hy,neg_add _ _ |>.symm⟩

/-- A countable pointwise bound on a compact disk can be made uniform. -/
theorem uniform (h : Body X) (k : Body K)
    (cover : ∀ x ∈ X, ∃ n : ℕ, x ∈ ((n:ℝ)+1) • K) :
    ∃ c : ℝ, 0 < c ∧ X ⊆ c • K := by
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp h.compact
  let _ : Nonempty X := ⟨⟨0,h.zero⟩⟩
  let F (n : ℕ) : Set X := Subtype.val ⁻¹' (((n:ℝ)+1) • K)
  have cf (n : ℕ) : IsClosed (F n) :=
    (k.compact.smul _).isClosed.preimage continuous_subtypeVal
  have hf : (⋃ n, F n) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr (cover _ x.property)
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed cf hf
  obtain ⟨W,hW,he⟩ := isOpen_induced_iff.mp (isOpen_interior (s := F n))
  have hw : y.val ∈ W := show y ∈ Subtype.val ⁻¹' W by rw [he]; exact hy
  let m : ℝ × E → E := fun z => (1-z.1) • y.val + z.1 • z.2
  have hm : Continuous m := by unfold m; fun_prop
  obtain ⟨u,v,hu,_,h₀,hv,hm'⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    h.compact (hW.preimage hm) (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa [m] using hw)
  obtain ⟨t,ht,h₁,ht'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ))).and
    (((gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (h₀ (mem_singleton _))))))).exists
  change 0 < t at ht
  change t < 1 at h₁
  let r := (n:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨2*r/t,by positivity,?_⟩
  intro x hx
  have hxy : m (t,x) ∈ X := h.convex y.property hx (sub_nonneg.mpr h₁.le) ht.le (by ring)
  have hz : m (t,x) ∈ r • K := by
    let z : X := ⟨m (t,x),hxy⟩
    have hz' : z ∈ interior (F n) := by
      rw [← he]
      exact hm' (show (t,x) ∈ u ×ˢ v from ⟨ht',hv hx⟩)
    exact (show z ∈ F n from interior_subset hz')
  obtain ⟨a,ha,ha'⟩ := hz
  obtain ⟨b,hb,hb'⟩ := (show y ∈ F n from interior_subset hy)
  change r • b = y.val at hb'
  dsimp only at ha'
  let c := (1-t) • (-b)
  have hc : c ∈ K := by
    have e := k.convex (k.neg b hb) k.zero (sub_nonneg.mpr h₁.le) ht.le (by ring)
    simpa [c] using e
  refine ⟨(1/2:ℝ) • a + (1/2:ℝ) • c,k.convex ha hc (by norm_num) (by norm_num) (by norm_num),?_⟩
  have eb : r • c = - ((1-t) • y.val) := by
    unfold c
    rw [smul_comm r,smul_neg,hb',smul_neg]
  dsimp only
  apply (smul_right_injective E ht.ne')
  dsimp only
  rw [smul_smul t (2*r/t),mul_div_cancel₀ _ ht.ne',mul_smul,smul_add,smul_comm r,ha',
    smul_comm r,eb]
  unfold m
  module

/- Uniform convergence to zero on a compact disk. -/
omit [T2Space E] [IsTopologicalAddGroup E] in
theorem small (h : IsCompact X) {u : ℕ → E} (hu : ∀ n, u n ∈ X)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n • u n) atTop (𝓝 0) := by
  apply tendsto_nhds.mpr
  intro W hw hz
  have hc : Continuous (fun z : ℝ × E => z.1 • z.2) := continuous_fst.smul continuous_snd
  obtain ⟨s,t,hs,_,h₀,ht,he⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    h (hw.preimage hc) (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa using hz)
  filter_upwards [ha (hs.mem_nhds (h₀ (mem_singleton _)))] with n hn
  exact he (show (a n,u n) ∈ s ×ˢ t from ⟨hn,ht (hu n)⟩)

theorem absorb (h : Body X) (hk : IsCompact K) (cv : Convex ℝ K) (z : (0:E) ∈ K)
    (step : ∀ x ∈ X, ∃ w ∈ K, ∃ y ∈ X, x = w + (1/2:ℝ) • y) : X ⊆ (2:ℝ) • K := by
  intro x hx
  have ex (n : ℕ) (u : E) (hu : u ∈ X) :
      ∃ v ∈ X, u - ((1/2:ℝ)^n) • v ∈ (2:ℝ) • K := by
    induction n generalizing u with
    | zero => exact ⟨u,hu,0,z,by simp⟩
    | succ n ih =>
      obtain ⟨w,hw,y,hy,rfl⟩ := step _ hu
      obtain ⟨v,hv,t,ht,he⟩ := ih _ hy
      refine ⟨v,hv,(1/2:ℝ) • w + (1/2:ℝ) • t,
        cv hw ht (by norm_num) (by norm_num) (by norm_num),?_⟩
      dsimp only at he
      rw [pow_succ,show y = (2:ℝ) • t + ((1/2:ℝ)^n) • v by rw [he,sub_add_cancel]]
      module
  choose v hv he using fun n => ex n x hx
  have ht := small h.compact hv (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have e := (tendsto_const_nhds (x := x)).sub ht
  rw [sub_zero] at e
  exact (hk.smul _).isClosed.mem_of_tendsto e (Eventually.of_forall he)


/-- Compactness of restriction means finite nets for the smaller disk, and
does not require a norm on the ambient space. -/
def Nets (Y X : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set E, s.Finite ∧ s ⊆ Y ∧
    ∀ y ∈ Y, ∃ a ∈ s, ∃ x ∈ X, y = a + ε • x

/-- The small cycles X are spanned modulo the boundaries D by finitely many
large cycles Y. In particular the result is algebraic even if the span of D
was not known in advance to be closed. -/
theorem finite_mod (h : Body X) (k : Body Y) (d : Body D) (net : Nets Y X)
    (cover : ∀ x ∈ X, ∃ n : ℕ, x ∈ ((n:ℝ)+1) • (Y + D)) :
    ∃ s : Set E, s.Finite ∧ s ⊆ Y ∧ X ⊆ Submodule.span ℝ (s ∪ D) := by
  obtain ⟨c,hc,e⟩ := uniform h (k.add d) cover
  obtain ⟨s,hs,hy,hn⟩ := net (1/2/c) (by positivity)
  let C := convexHull ℝ (insert 0 s)
  have sub : insert 0 s ⊆ C := subset_convexHull _ _
  have hC : IsCompact C := (hs.insert 0).isCompact_convexHull ℝ
  have cv : Convex ℝ C := convex_convexHull _ _
  let K := c • (C + D)
  have hK : IsCompact K := (hC.add d.compact).smul _
  have h₀ : (0:E) ∈ K := ⟨0,⟨0,sub (mem_insert _ _),0,d.zero,zero_add _⟩,smul_zero _⟩
  have step (x : E) (hx : x ∈ X) : ∃ w ∈ K, ∃ y ∈ X, x = w + (1/2:ℝ) • y := by
    obtain ⟨_,⟨y,hey,b,hb,rfl⟩,rfl⟩ := e hx
    obtain ⟨a,ha,z,hz,rfl⟩ := hn _ hey
    exact ⟨c • (a+b),⟨_,⟨a,sub (mem_insert_of_mem _ ha),b,hb,rfl⟩,rfl⟩,z,hz,
      by dsimp only; rw [smul_add,smul_add,smul_smul,mul_div_cancel₀ _ hc.ne',smul_add]; abel⟩
  let P := Submodule.span ℝ (s ∪ D)
  have hP : C ⊆ P := convexHull_min (by
    rintro x (rfl|hx)
    · exact P.zero_mem
    · exact Submodule.subset_span (Or.inl hx)) P.convex
  refine ⟨s,hs,hy,?_⟩
  intro x hx
  obtain ⟨_,⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩,rfl⟩ :=
    absorb h hK ((cv.add d.convex).smul _) h₀ step hx
  exact P.smul_mem (2:ℝ) (P.smul_mem c (P.add_mem (hP ha) (Submodule.subset_span (Or.inr hb))))

end Oka.Grauert.Disk
