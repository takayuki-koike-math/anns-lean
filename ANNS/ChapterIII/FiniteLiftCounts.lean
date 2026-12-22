module

public import ANNS.ChapterIII.FiniteOpenCover
public import ANNS.ChapterIII.FiniteLiftTriangulation
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Connected.Clopen

/-! # Recognizing compatible lifts by fiber counts

For a finite open proper map it suffices to triangulate the base so that
the total fiber size and the number of points in each marked closed subset
are constant on open simplices. The subsets need not be saturated.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations
namespace FiniteLift
open CWBridge

variable {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : Triangulation Y ι} {p : X → Y}

open Filter

/-- A closed condition on finitely many continuous branches is constant on
each branch when the number of marked branches does not change. -/
theorem constant_membership {I : Type} [Finite I] [PreconnectedSpace Y]
    (g : I → Y → X) (hg : ∀ i, Continuous (g i)) {A : Set X} (ha : IsClosed A)
    (hc : ∀ y z, {i | g i y ∈ A}.ncard = {i | g i z ∈ A}.ncard)
    (i : I) (y z : Y) (hy : g i y ∈ A) : g i z ∈ A := by
  let M (w : Y) := {j | g j w ∈ A}
  have ho : IsOpen (g i ⁻¹' A) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro w hw
    have hn : ∀ᶠ u in 𝓝 w, ∀ j, g j u ∈ A → g j w ∈ A := by
      apply eventually_all.mpr
      intro j
      by_cases hj : g j w ∈ A
      · exact Eventually.of_forall fun _ _ => hj
      filter_upwards [(ha.isOpen_compl.preimage (hg j)).mem_nhds hj] with u hu
      exact fun h => (hu h).elim
    filter_upwards [hn] with u hu
    have he : M u = M w := Set.eq_of_subset_of_ncard_le (fun j => hu j)
      (hc w u).le (M w).toFinite
    exact show i ∈ M u from he.symm ▸ (show i ∈ M w from hw)
  have he := IsClopen.eq_univ ⟨ha.preimage (hg i),ho⟩ ⟨y,hy⟩
  exact show z ∈ g i ⁻¹' A from he.symm ▸ mem_univ z

/-- Counting is unchanged on passage to a restriction. -/
def fiberEquiv (p : X → Y) {S : Set Y} (y : S) :
    ↥((S.restrictPreimage p) ⁻¹' {y}) ≃ ↥(p ⁻¹' {y.val}) where
  toFun x := ⟨x.val.val,congrArg Subtype.val (show S.restrictPreimage p x.val = y from x.property)⟩
  invFun x := ⟨⟨x.val,show p x.val ∈ S from
    (show p x.val = y.val from x.property).symm ▸ y.property⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [T2Space X]

theorem over_faces_of_count (hp : IsProperMap p) (ho : IsOpenMap p)
    (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hc : ∀ {y z}, Shared T y z → (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard) :
    OverFaces p T := by
  intro s _
  apply covering_of_constant_fibers hp.continuous.restrictPreimage (ho.restrictPreimage _)
    (hp.isClosedMap.restrictPreimage _)
  · intro y
    let := (hf y.val).to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_injective _ (fiberEquiv p y).injective)
  intro y z
  exact (Nat.card_congr (fiberEquiv p y)).trans ((hc ⟨s,y.property,z.property⟩).trans
    (Nat.card_congr (fiberEquiv p z)).symm)

omit [T2Space X] in
theorem SameSheet.marked {x z : X} (he : SameSheet p T x z) (h : OverFaces p T)
    (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hd : ∀ {y u}, Shared T y u → (p ⁻¹' {y}).ncard = (p ⁻¹' {u}).ncard)
    {A : Set X} (ha : IsClosed A)
    (hc : ∀ {y u}, Shared T y u → (A ∩ p ⁻¹' {y}).ncard = (A ∩ p ⁻¹' {u}).ncard)
    (hx : x ∈ A) : z ∈ A := by
  obtain ⟨s,hs,hx',hz',k,hk,ek,ez⟩ := he
  let S := stratum T s
  let I := ↥(p ⁻¹' {p x})
  let _ : Finite I := (hf (p x)).to_subtype
  let _ : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp (stratum_preconnected hs)
  have ex (i : I) : ∃ f : Y → X, SectionOn p S f ∧ f (p x) = i.val := by
    have ei : p i.val = p x := i.property
    obtain ⟨f,hf',hi⟩ := section_on_stratum h hs
      (show p i.val ∈ stratum T s by rwa [ei])
    exact ⟨f,hf',(congrArg f ei.symm).trans hi⟩
  choose g hg eg using ex
  let G (i : I) (y : S) := g i y.val
  have hG (i : I) : Continuous (G i) := continuousOn_iff_continuous_domRestrict.mp (hg i).1
  have count (y : S) : {i | G i y ∈ A}.ncard = (A ∩ p ⁻¹' {y.val}).ncard := by
    let f (i : I) := G i y
    have hi : Injective f := by
      intro i j e
      have eq := (hg i).unique (hg j) (h _ hs) (stratum_preconnected hs) y.property e
      exact Subtype.ext ((eg i).symm.trans ((eq hx').trans (eg j)))
    have hr : range f = p ⁻¹' {y.val} :=
      Set.eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => (hg i).2 _ y.property)
        (by rw [Set.ncard_range_of_injective hi]; exact (hd ⟨s,y.property,hx'⟩).le) (hf _)
    have hb : BijOn f {i | G i y ∈ A} (A ∩ p ⁻¹' {y.val}) := by
      refine ⟨fun i hi' => ⟨hi',(hg i).2 _ y.property⟩,hi.injOn,?_⟩
      rintro u ⟨hu,hu'⟩
      obtain ⟨i,rfl⟩ := hr.ge hu'
      exact ⟨i,hu,rfl⟩
    exact hb.ncard_eq
  let i : I := ⟨x,rfl⟩
  have hi : G i ⟨p x,hx'⟩ ∈ A := by
    change g i (p x) ∈ A
    rw [eg]
    exact hx
  have hz := constant_membership G hG ha (fun y u =>
    (count y).trans ((hc ⟨s,y.property,u.property⟩).trans (count u).symm))
    i _ ⟨p z,hz'⟩ hi
  have heq := (hg i).unique hk (h _ hs) (stratum_preconnected hs) hx' ((eg i).trans ek.symm)
  exact (show G i ⟨p z,hz'⟩ = z from (heq hz').trans ez) ▸ hz

variable [T2Space Y]

theorem count_cells (hp : IsProperMap p) (ho : IsOpenMap p) (hf : ∀ y, (p ⁻¹' {y}).Finite)
    (hc : ∀ {y z}, Shared T y z → (p ⁻¹' {y}).ncard = (p ⁻¹' {z}).ncard) :
    ∃ U : Triangulation X (Finset ι × X), ∀ A : Set X, IsClosed A →
      (∀ {y z}, Shared T y z → (A ∩ p ⁻¹' {y}).ncard = (A ∩ p ⁻¹' {z}).ncard) →
        OnFaces U A := by
  have h := over_faces_of_count hp ho hf hc
  obtain ⟨U,hu⟩ := sheet_cells hp hf h
  exact ⟨U,fun _ ha hd => hu _ ha (fun he => he.marked h hf hc ha hd)⟩

end FiniteLift
end ANNS.ChapterIII.Triangulations
