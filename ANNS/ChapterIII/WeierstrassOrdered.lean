module

public import ANNS.ChapterIII.WeierstrassJointCounts
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Order.IntermediateValue

/-! # ANNS III.2.55. Ordered real root functions

On a contractible, locally path connected base, constant cardinality of
the complex fibers gives global sheets. Real sheets are selected by
conjugation and their order is determined at a single base point.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

open Set Function
open scoped Classical

namespace ANNS.ChapterIII.Triangulations.WeierstrassLift
open FiniteLift

variable {Y I : Type} [TopologicalSpace Y] {n d : ℕ} {a : Y → Fin n → ℂ}
  {b : I → Fin d → Y → ℂ}

private theorem lift_unique [PreconnectedSpace Y] (h : IsCoveringMap (proj a))
    {g f : Y → ℝ} (hg : Continuous g) (hf : Continuous f)
    (eg : ∀ y, (y,(g y : ℂ)) ∈ locus a) (ef : ∀ y, (y,(f y : ℂ)) ∈ locus a)
    {w : Y} (hw : g w = f w) : g = f := by
  let G : Y → locus a := fun y => ⟨(y,g y),eg y⟩
  let F : Y → locus a := fun y => ⟨(y,f y),ef y⟩
  have hG : Continuous G :=
    (continuous_id.prodMk (Complex.continuous_ofReal.comp hg)).subtype_mk _
  have hF : Continuous F :=
    (continuous_id.prodMk (Complex.continuous_ofReal.comp hf)).subtype_mk _
  have eq : G = F := h.eq_of_comp_eq hG hF rfl w
    (Subtype.ext (Prod.ext rfl (congrArg Complex.ofReal hw)))
  exact funext fun y => congrArg (fun x : locus a => x.val.2.re) (congrFun eq y)

variable [ContractibleSpace Y] [LocallyPathConnectedSpace Y]

private theorem real_lift (h : IsCoveringMap (proj a))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (w : Y) (t : ℝ) (ht : (w,(t : ℂ)) ∈ locus a) :
    ∃ g : Y → ℝ, Continuous g ∧ g w = t ∧ ∀ y, (y,(g y : ℂ)) ∈ locus a := by
  let x : locus a := ⟨(w,t),ht⟩
  obtain ⟨q,⟨hq,he⟩,_⟩ := h.existsUnique_continuousMap_lifts (ContinuousMap.id Y) w x rfl
  let r : locus a → locus a := fun u => ⟨(u.val.1,star u.val.2),hr _ _ u.property⟩
  have hR : Continuous r :=
    ((continuous_fst.comp continuous_subtypeVal).prodMk
      (continuous_snd.comp continuous_subtypeVal).star).subtype_mk _
  have eq : r ∘ q = q := by
    apply h.eq_of_comp_eq (hR.comp q.continuous) q.continuous rfl w
    rw [comp_apply,hq]
    exact Subtype.ext (Prod.ext rfl (Complex.conj_ofReal t))
  refine ⟨fun y => (q y).val.2.re,Complex.continuous_re.comp
    (continuous_snd.comp (continuous_subtypeVal.comp q.continuous)),?_,?_⟩
  · change (q w).val.2.re = t
    rw [hq]
    rfl
  intro y
  have fix : star (q y).val.2 = (q y).val.2 :=
    congrArg (fun u : locus a => u.val.2) (congrFun eq y)
  have first : (q y).val.1 = y := congrFun he y
  have pair : (y,((q y).val.2.re : ℂ)) = (q y).val :=
    Prod.ext first.symm (Complex.conj_eq_iff_re.mp fix)
  rw [pair]
  exact (q y).property

private theorem marked_section {X : Type} [TopologicalSpace X] {p : X → Y}
    (h : IsCoveringMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hc : ∀ y z, (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard)
    {A : Set X} (ha : IsClosed A)
    (hd : ∀ y z, (A ∩ p ⁻¹' {y}).ncard = (A ∩ p ⁻¹' {z}).ncard)
    {g : Y → X} (hg : Continuous g) (eg : ∀ y, p (g y) = y)
    (y z : Y) (hy : g y ∈ A) : g z ∈ A := by
  let J := ↥(p ⁻¹' {y})
  let : Finite J := (hf y).to_subtype
  have lifts (j : J) : ∃ f : Y → X, Continuous f ∧ f y = j.val ∧ p ∘ f = id := by
    obtain ⟨q,⟨hq,he⟩,_⟩ :=
      h.existsUnique_continuousMap_lifts (ContinuousMap.id Y) y j.val j.property
    exact ⟨q,q.continuous,hq,he⟩
  choose f cf fy pf using lifts
  have count (w : Y) : {j | f j w ∈ A}.ncard = (A ∩ p ⁻¹' {w}).ncard := by
    let u (j : J) := f j w
    have hi : Injective u := by
      intro i j e
      have he := h.eq_of_comp_eq (cf i) (cf j) ((pf i).trans (pf j).symm) w e
      exact Subtype.ext ((fy i).symm.trans ((congrFun he y).trans (fy j)))
    have hs : range u = p ⁻¹' {w} :=
      Set.eq_of_subset_of_ncard_le (range_subset_iff.mpr fun j => congrFun (pf j) w)
        (by rw [Set.ncard_range_of_injective hi]; exact (hc w y).le) (hf w)
    apply Set.BijOn.ncard_eq (f := u)
    refine ⟨fun j hj => ⟨hj,congrFun (pf j) w⟩,hi.injOn,?_⟩
    rintro v ⟨hv,hw⟩
    obtain ⟨j,rfl⟩ := hs.ge hw
    exact ⟨j,hv,rfl⟩
  let j : J := ⟨g y,eg y⟩
  have eq : f j = g := h.eq_of_comp_eq (cf j) hg
    ((pf j).trans (funext eg).symm) y (fy j)
  rw [← eq] at hy ⊢
  exact constant_membership f cf ha
    (fun u v => (count u).trans ((hd u v).trans (count v).symm)) j y z hy

/-- Increasing enumeration of all distinct real roots, respecting every marked cut. -/
theorem ordered_roots [T2Space Y] (ha : Continuous a) (hb : ∀ i j, Continuous (b i j))
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    (hc : ∀ y z, ((proj a) ⁻¹' {y}).ncard = ((proj a) ⁻¹' {z}).ncard)
    (hd : ∀ i y z, (cut a b i ∩ (proj a) ⁻¹' {y}).ncard =
      (cut a b i ∩ (proj a) ⁻¹' {z}).ncard) :
    ∃ (m : ℕ) (g : Fin m → Y → ℝ), (∀ i, Continuous (g i)) ∧
      (∀ y, StrictMono (fun i => g i y)) ∧
      (∀ y (t : ℝ), (y,(t : ℂ)) ∈ locus a ↔ ∃ i, g i y = t) ∧
      (∀ i j y z, cutValue b j y (g i y : ℂ) = 0 → cutValue b j z (g i z : ℂ) = 0) := by
  have h := covering_of_constant_fibers (proper ha).continuous (isOpenMap ha)
    (proper ha).isClosedMap (finite a) hc
  obtain ⟨w⟩ := (inferInstance : Nonempty Y)
  have hS : {t : ℝ | (w,(t : ℂ)) ∈ locus a}.Finite := by
    refine (finite_range (fun i => (roots (a w) i).re)).subset ?_
    intro t ht
    obtain ⟨i,hi⟩ := (root_iff a w _).mp ht
    exact ⟨i,congrArg Complex.re hi.symm⟩
  let S := hS.toFinset
  let E : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have mem (i : Fin S.card) : (w,((E i).val : ℂ)) ∈ locus a :=
    hS.mem_toFinset.mp (E i).property
  choose g cg gw gl using fun i => real_lift h hr w (E i).val (mem i)
  refine ⟨S.card,g,cg,?_,?_,?_⟩
  · intro y i j hij
    have lt : g i w < g j w := by
      rw [gw,gw]
      exact E.strictMono hij
    by_contra! hge
    obtain ⟨u,hu⟩ := intermediate_value_univ₂ (cg i) (cg j) lt.le hge
    exact lt.ne (congrFun (lift_unique h (cg i) (cg j) (gl i) (gl j) hu) w)
  · intro y t
    constructor
    · intro ht
      obtain ⟨f,cf,fy,fl⟩ := real_lift h hr y t ht
      obtain ⟨i,hi⟩ := E.surjective ⟨f w,hS.mem_toFinset.mpr (fl w)⟩
      have eq := lift_unique h (cg i) cf (gl i) fl ((gw i).trans (congrArg Subtype.val hi))
      exact ⟨i,(congrFun eq y).trans fy⟩
    rintro ⟨i,rfl⟩
    exact gl i y
  intro i j y z hy
  let G : Y → locus a := fun u => ⟨(u,g i u),gl i u⟩
  have cG : Continuous G :=
    (continuous_id.prodMk (Complex.continuous_ofReal.comp (cg i))).subtype_mk _
  exact marked_section h (finite a) hc (closed_cut a hb j) (hd j) cG (fun _ => rfl) y z hy

end ANNS.ChapterIII.Triangulations.WeierstrassLift
