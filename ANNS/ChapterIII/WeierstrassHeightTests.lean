module

public import ANNS.ChapterIII.WeierstrassHeights
public import ANNS.ChapterIII.WeierstrassPairTests
public import ANNS.ChapterIII.WeierstrassJointCounts

/-! # Detecting collisions among ordered real parts in all dimensions

Equality of real parts is equality of two diagonal values among
zᵢ + conjugate zⱼ. A constant number of distinct pair values makes the
whole equivalence relation locally constant on the space of enumerations.
A proper quotient descends the tests to coefficient space.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped Classical

open Set Filter Function Topology ANNS.RootContinuity ANNS.SimplicialStars
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {J Y : Type} [TopologicalSpace Y] {n : ℕ}

theorem local_kernel [Finite J] (v : Y → J → ℂ)
    (hv : ∀ i, Continuous fun y => v y i)
    (hc : ∀ y z, (range (v y)).ncard = (range (v z)).ncard)
    (i j : J) : IsOpen {y | v y i = v y j} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have he : ∀ᶠ z in 𝓝 y, ∀ k l, v z k = v z l → v y k = v y l := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro l
    by_cases h : v y k = v y l
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [(isClosed_eq (hv k) (hv l)).isOpen_compl.mem_nhds h] with z hz
    exact fun he' => (hz he').elim
  filter_upwards [he] with z hz
  obtain ⟨f,hf⟩ := (factorsThrough_iff (f := v z) (v y)).mp fun _ _ h => hz _ _ h
  have hin : InjOn f (range (v z)) := (Set.ncard_image_iff (finite_range _)).mp (by
    rw [← range_comp,← hf,hc y z])
  apply hin (mem_range_self i) (mem_range_self j)
  exact (congrFun hf i).symm.trans ((show v y i = v y j from hy).trans (congrFun hf j))

def sums (z : Fin n → ℂ) (p : Fin n × Fin n) : ℂ := z p.1 + star (z p.2)

theorem sums_range {z w : Fin n → ℂ} (he : coefficients z = coefficients w) :
    range (sums z) = range (sums w) := by
  have h (t : ℂ) := (eval_coefficients_zero z t).symm.trans
    ((show (coefficientPolynomial (coefficients z)).val.eval t = 0 ↔
        (coefficientPolynomial (coefficients w)).val.eval t = 0 by rw [he]).trans
      (eval_coefficients_zero w t))
  ext t
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    obtain ⟨u,hu⟩ := (h _).mp ⟨i,rfl⟩
    obtain ⟨v,hv⟩ := (h _).mp ⟨j,rfl⟩
    exact ⟨(u,v),by simp only [sums,← hu,← hv]⟩
  rintro ⟨⟨i,j⟩,rfl⟩
  obtain ⟨u,hu⟩ := (h _).mpr ⟨i,rfl⟩
  obtain ⟨v,hv⟩ := (h _).mpr ⟨j,rfl⟩
  exact ⟨(u,v),by simp only [sums,← hu,← hv]⟩

theorem diagonal_eq (z : Fin n → ℂ) (i j : Fin n) :
    sums z (i,i) = sums z (j,j) ↔ (z i).re = (z j).re := by
  simp only [sums,Complex.star_def,Complex.add_conj,Complex.ofReal_inj]
  exact mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)

theorem height_eq_open {a : Y → Fin n → ℂ} (ha : Continuous a)
    (ht : ∀ k : Fin (n*n+1), ∀ y z, pairTest a k y = 0 ↔ pairTest a k z = 0)
    (i j : Fin n) : IsOpen {y | heights (a y) i = heights (a y) j} := by
  let S := {z : Fin n → ℂ | Monotone (fun i => (z i).re)}
  have hs : IsClosed S := isClosed_monotone.preimage
    (continuous_pi fun k => Complex.continuous_re.comp (continuous_apply k))
  let p : S → Fin n → ℂ := fun z => coefficients z.val
  have hp : IsProperMap p := coefficients_proper.comp hs.isClosedEmbedding_subtypeVal.isProperMap
  let Z := p ⁻¹' range a
  let q := (range a).restrictPreimage p
  have hq : IsQuotientMap q := by
    apply (hp.isClosedMap.restrictPreimage _).isQuotientMap hp.continuous.restrictPreimage
    intro v
    let z : S := ⟨byHeight v.val,heights_monotone _⟩
    have he : p z = v.val := coefficients_byHeight _
    exact ⟨⟨z,show p z ∈ range a by rw [he]; exact v.property⟩,Subtype.ext he⟩
  let V (z : Z) := sums z.val.val
  have hc (u v : Z) : (range (V u)).ncard = (range (V v)).ncard := by
    obtain ⟨y,hy⟩ := (show p u.val ∈ range a from u.property)
    obtain ⟨z,hz⟩ := (show p v.val ∈ range a from v.property)
    have equ : coefficients (roots (a y)) = coefficients u.val.val := (coefficients_roots _).trans hy
    have eqv : coefficients (roots (a z)) = coefficients v.val.val := (coefficients_roots _).trans hz
    unfold V
    rw [← sums_range equ,← sums_range eqv]
    exact pair_count (u := roots (a y)) (v := roots (a z)) fun k => ht k y z
  have ho : IsOpen {c : range a | heights c.val i = heights c.val j} := by
    apply hq.isCoinducing.isOpen_preimage.mp
    have eq : q ⁻¹' {c | heights c.val i = heights c.val j} =
        {z | V z (i,i) = V z (j,j)} := by
      ext z
      change heights (coefficients z.val.val) i = heights (coefficients z.val.val) j ↔ _
      rw [heights_sorted _ z.val.property,heights_sorted _ z.val.property]
      exact (diagonal_eq z.val.val i j).symm
    rw [eq]
    apply local_kernel V _ hc
    intro k
    exact ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal)).add
      ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_subtypeVal)).star
  exact ho.preimage (ha.subtype_mk fun y => mem_range_self y)

theorem height_eq [PreconnectedSpace Y] {a : Y → Fin n → ℂ} (ha : Continuous a)
    (ht : ∀ k : Fin (n*n+1), ∀ y z, pairTest a k y = 0 ↔ pairTest a k z = 0)
    (i j : Fin n) (y z : Y) (hy : heights (a y) i = heights (a y) j) :
    heights (a z) i = heights (a z) j := by
  have hc (u : Fin n) : Continuous (fun t => heights (a t) u) :=
    (continuous_apply u).comp ((heights_continuous n).comp ha)
  have e := IsClopen.eq_univ ⟨isClosed_eq (hc i) (hc j),height_eq_open ha ht i j⟩ ⟨y,hy⟩
  exact e.ge (mem_univ z)

end ANNS.ChapterIII.Triangulations.WeierstrassLift
