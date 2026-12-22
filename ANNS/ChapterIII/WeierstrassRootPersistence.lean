module

public import ANNS.ChapterIII.WeierstrassHeightFlags

/-! # Persistence of real roots along a height stratum

Separate the distinct roots in the complex plane. Openness of the
projection keeps each neighborhood occupied. When the number of distinct
roots is unchanged, the root in each neighborhood is unique.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter Function Topology
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {X : Type} [TopologicalSpace X] {n : ℕ} {a : X → Fin n → ℂ}

theorem unique_root_near (ha : Continuous a) {x : X} {z : ℂ} (hz : (x,z) ∈ locus a) :
    ∃ N ∈ 𝓝 z, ∀ᶠ y in 𝓝 x,
      ((proj a) ⁻¹' {x}).ncard = ((proj a) ⁻¹' {y}).ncard →
      ∀ u v : locus a, proj a u = y → proj a v = y →
        u.val.2 ∈ N → v.val.2 ∈ N → u = v := by
  let c (u : locus a) := u.val.2
  have hc : Continuous c := continuous_snd.comp continuous_subtypeVal
  let F := (proj a) ⁻¹' {x}
  let _ : Finite F := (finite a x).to_subtype
  let j (u : F) := c u.val
  have hj (u : F) : j u ∈ c '' F := ⟨u.val,u.property,rfl⟩
  have hz' : z ∈ c '' F := ⟨⟨(x,z),hz⟩,rfl,rfl⟩
  have inj : Injective j := by
    intro u v e
    have hu : proj a u.val = x := u.property
    have hv : proj a v.val = x := v.property
    exact Subtype.ext (Subtype.ext (Prod.ext (hu.trans hv.symm) e))
  obtain ⟨N,ho,hd⟩ := ((finite a x).image c).t2_separation
  have hn : ∀ᶠ y in 𝓝 x, ∀ r : F, y ∈ proj a '' (c ⁻¹' N (j r)) := by
    apply eventually_all.mpr
    intro r
    exact ((isOpenMap ha) _ ((ho (j r)).2.preimage hc)).mem_nhds
      ⟨r.val,(ho (j r)).1,r.property⟩
  refine ⟨N z,(ho z).2.mem_nhds (ho z).1,?_⟩
  filter_upwards [hn] with y hy
  intro he
  have hits (r : F) : ∃ u : locus a, c u ∈ N (j r) ∧ proj a u = y := hy r
  choose f hf hp using hits
  have hi : Injective f := by
    intro r s e
    exact inj (hd.elim_set (hj r) (hj s) (c (f r)) (hf r) (by rw [e]; exact hf s))
  have all : range f = (proj a) ⁻¹' {y} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (finite a y)
    · exact range_subset_iff.mpr fun r => hp r
    rw [Set.ncard_range_of_injective hi]
    exact he.ge
  have index (r : F) (h : c (f r) ∈ N z) : j r = z :=
    hd.elim_set (hj r) hz' (c (f r)) (hf r) h
  intro u v hu hv h₁ h₂
  obtain ⟨r,rfl⟩ := all.ge (show u ∈ (proj a) ⁻¹' {y} from hu)
  obtain ⟨s,rfl⟩ := all.ge (show v ∈ (proj a) ⁻¹' {y} from hv)
  exact congrArg f (inj ((index r h₁).trans (index s h₂).symm))

/-- An index representing a real root still does so when the heights
coinciding with this index stay together and the root count stays fixed. -/
theorem root_persistence (ha : Continuous a)
    (hr : ∀ y z, (y,z) ∈ locus a → (y,star z) ∈ locus a)
    {i : Fin n} {x : X} (hx : (x,(height a i x : ℂ)) ∈ locus a) :
    ∀ᶠ y in 𝓝 x,
      (∀ j, height a j x = height a i x → height a j y = height a i y) →
      ((proj a) ⁻¹' {x}).ncard = ((proj a) ⁻¹' {y}).ncard →
      (y,(height a i y : ℂ)) ∈ locus a := by
  obtain ⟨N,hN,hu⟩ := unique_root_near ha hx
  let r : locus a := ⟨(x,height a i x),hx⟩
  let c (u : locus a) := u.val.2
  have hc : Continuous c := continuous_snd.comp continuous_subtypeVal
  have hp : Continuous (proj a) := continuous_fst.comp continuous_subtypeVal
  have ht : ∀ᶠ u in 𝓝 r, ∀ j, (c u).re = height a j (proj a u) →
      height a j x = height a i x := by
    apply eventually_all.mpr
    intro j
    by_cases h : height a j x = height a i x
    · exact Eventually.of_forall fun _ _ => h
    have hn : r ∉ {u | (c u).re = height a j (proj a u)} := fun e => h (Eq.symm e)
    have hcl : IsClosed {u | (c u).re = height a j (proj a u)} :=
      isClosed_eq (Complex.continuous_re.comp hc) ((height_continuous ha j).comp hp)
    filter_upwards [hcl.isOpen_compl.mem_nhds hn] with u hne
    exact fun e => (hne e).elim
  have hs : N ∈ 𝓝 (star (c r)) := by
    change N ∈ 𝓝 (star (height a i x : ℂ))
    rw [Complex.star_def,Complex.conj_ofReal]
    exact hN
  let U := {u : locus a | c u ∈ N ∧ star (c u) ∈ N ∧
    ∀ j, (c u).re = height a j (proj a u) → height a j x = height a i x}
  have hm : c ⁻¹' N ∈ 𝓝 r := (hc.tendsto r) hN
  have hms : {u | star (c u) ∈ N} ∈ 𝓝 r := (hc.star.tendsto r) hs
  have hU : U ∈ 𝓝 r := inter_mem hm (inter_mem hms ht)
  have hv : proj a '' U ∈ 𝓝 x := (isOpenMap ha).image_mem_nhds hU
  filter_upwards [hu,hv] with y hy hy'
  intro hi he
  obtain ⟨u,hu',rfl⟩ := hy'
  let v : locus a := ⟨(proj a u,star (c u)),hr (proj a u) (c u) u.property⟩
  have eq : v = u := hy he v u rfl rfl hu'.2.1 hu'.1
  have hreal : star (c u) = c u := congrArg c eq
  obtain ⟨j,hj⟩ := height_at_root (a := a) (y := proj a u) (z := c u) u.property
  have e : (c u).re = height a i (proj a u) := hj.trans (hi j (hu'.2.2 j hj))
  have ez : c u = (height a i (proj a u) : ℂ) :=
    (Complex.conj_eq_iff_re.mp hreal).symm.trans (congrArg Complex.ofReal e)
  rw [← ez]
  exact u.property

end ANNS.ChapterIII.Triangulations.WeierstrassLift
