module

public import ANNS.ChapterI.NativeIdentityFlatZero
public import ANNS.ChapterI.NativeCechParallelEdge
public import ANNS.ChapterI.CechComplexCoefficients

/-! # Literal constant Cech cochains and identity-transition parallel sections

Constant sections are constructed in the actual fibers and their actual
restriction maps agree. Empty intersections contribute zero components.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold Classical

namespace ANNS.NativeIdentityFlat
open BundleConnection.Primal NativeCechForms

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : CousinData.Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (ht : ∀ i j x,x ∈ c.U i → x ∈ c.U j → c.transition i j x=1)
    {κ : Type*} (U : κ → Opens M)

def constantCochain (q : ℕ) : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q →ₗ[ℂ]
    Cochain A U 0 q where
  toFun a t := if h : (intersection U t : Set M).Nonempty then
    constantForm c hc A ht (intersection U t) (a ⟨t,h⟩) else 0
  map_add' a b := by
    funext t
    by_cases h : (intersection U t : Set M).Nonempty
    · simp only [dite_eq_left h,Pi.add_apply]
      exact (constantLM c hc A ht (intersection U t)).map_add _ _
    · simp only [dite_eq_right h,Pi.add_apply,add_zero]
  map_smul' z a := by
    funext t
    by_cases h : (intersection U t : Set M).Nonempty
    · simp only [dite_eq_left h,Pi.smul_apply,RingHom.id_apply]
      exact (constantLM c hc A ht (intersection U t)).map_smul z _
    · simp only [dite_eq_right h,Pi.smul_apply,smul_zero]

theorem constantCochain_apply (q : ℕ)
    (a : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q)
    (t : CechCochains.Tuple (fun i ↦ (U i : Set M)) q) :
    constantCochain c hc A ht U q a t.val=constantForm c hc A ht (intersection U t.val) (a t) :=
  dite_eq_left t.property

theorem constantCochain_closed (q : ℕ)
    (a : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q) :
    differential A (c.nativePrimalConnection hc A) U 0 q (constantCochain c hc A ht U q a)=0 := by
  funext t
  by_cases h : (intersection U t : Set M).Nonempty
  · change NativeOpenFlat.d c hc A (intersection U t) 0 (constantCochain c hc A ht U q a t)=0
    rw [constantCochain_apply c hc A ht U q a ⟨t,h⟩]
    exact constantForm_closed c hc A ht (intersection U t) _
  · change Open.d A (c.nativePrimalConnection hc A) (intersection U t) 0
      (if h : (intersection U t : Set M).Nonempty then _ else 0)=0
    rw [dite_eq_right h,map_zero]

theorem constantCochain_injective (q : ℕ) : Function.Injective (constantCochain c hc A ht U q) := by
  intro a b h
  funext t
  obtain ⟨x,hx⟩ := t.property
  have H := congrArg (fun d : Cochain A U 0 q ↦
    (d t.val).val x (fun i : Fin 0 ↦ i.elim0)) h
  rw [constantCochain_apply c hc A ht U q a t,constantCochain_apply c hc A ht U q b t,
    constantForm_apply c hc A ht (intersection U t.val) _ hx,
    constantForm_apply c hc A ht (intersection U t.val) _ hx] at H
  exact H

variable (j : κ → A.Index) (hj : ∀ i,(U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → κ),(intersection U t : Set M).Nonempty → ContractibleSpace (intersection U t))

def constantParallelEquiv (q : ℕ) :
    CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q ≃ₗ[ℂ]
      NativeCechFlat.parallelCochains c hc A U q :=
  LinearEquiv.ofBijective ((constantCochain c hc A ht U q).codRestrict _
    (constantCochain_closed c hc A ht U q)) (by
    constructor
    · intro a b h
      exact constantCochain_injective c hc A ht U q (congrArg Subtype.val h)
    · intro a
      have hex : ∀ t : CechCochains.Tuple (fun i ↦ (U i : Set M)) q,
          ∃ v,constantForm c hc A ht (intersection U t.val) v=a.val t.val := by
        intro t
        let := hU q t.val t.property
        let x : intersection U t.val := ⟨t.property.choose,t.property.choose_spec⟩
        let e := constantCyclesEquiv c hc A ht (intersection U t.val) (j (t.val 0))
          (fun _ hx ↦ hj (t.val 0) (hx 0)) x
        obtain ⟨v,hv⟩ := e.surjective ⟨a.val t.val,congrFun a.property t.val⟩
        exact ⟨v,congrArg Subtype.val hv⟩
      choose b hb using hex
      refine ⟨b,Subtype.ext ?_⟩
      funext t
      change constantCochain c hc A ht U q b t=a.val t
      by_cases h : (intersection U t : Set M).Nonempty
      · rw [constantCochain_apply c hc A ht U q b ⟨t,h⟩]
        exact hb ⟨t,h⟩
      · change (if h : (intersection U t : Set M).Nonempty then _ else 0)=a.val t
        rw [dite_eq_right h]
        exact (empty_component A U 0 q a.val t h).symm)

theorem constantParallelEquiv_apply (q : ℕ)
    (a : CechCochains.Cochain (fun i ↦ (U i : Set M)) (Fin r → ℂ) q) :
    (constantParallelEquiv c hc A ht U j hj hU q a).val=constantCochain c hc A ht U q a := rfl

end ANNS.NativeIdentityFlat
