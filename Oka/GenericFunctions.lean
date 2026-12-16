module

public import Oka.SteinDimension

/-! Baire-category selection. A finite tuple in a complete space of functions detects all
nonzero tests, parametrized by an open set of smaller real dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {B : Type} [TopologicalSpace B] [AddCommGroup B] [Module ℂ B]
  [IsTopologicalAddGroup B] [ContinuousSMul ℂ B]
variable {J : Type} [Fintype J] {G K : Set V}
open Module


structure Test (B V : Type) [TopologicalSpace B] [AddCommGroup B] [Module ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (G : Set V) where
  eval : B → V → ℂ
  cont : ∀ b z, z ∈ G → ContinuousAt (fun p : B × V => eval p.1 p.2) (b,z)
  diff : ∀ b z, z ∈ G → DifferentiableAt ℂ (eval b) z
  perturb : ∀ a b (c : ℂ) z, z ∈ G → eval (a + c • b) z = eval a z + c * eval b z

namespace Test
variable (E : Test B V G)

def detects (K : Set V) : Set (J → B) := {a | ∀ z ∈ K, ∃ j, E.eval (a j) z ≠ 0}

omit [FiniteDimensional ℂ V] [Fintype J] [IsTopologicalAddGroup B] [ContinuousSMul ℂ B] in
theorem isOpen (hk : IsCompact K) (hi : K ⊆ G) : IsOpen (E.detects (J := J) K) := by
  rw [isOpen_iff_mem_nhds]
  intro a ha
  let S := {p : (J → B) × V | ∃ j, E.eval (p.1 j) p.2 ≠ 0}
  have hs : {a} ×ˢ K ⊆ interior S := by
    rintro ⟨b,z⟩ ⟨(rfl : b = a),hz⟩
    obtain ⟨j,hj⟩ := ha z hz
    apply mem_interior_iff_mem_nhds.mpr
    have h : Continuous (fun p : (J → B) × V => (p.1 j,p.2)) :=
      ((continuous_apply j).comp continuous_fst).prodMk continuous_snd
    filter_upwards [(h.tendsto (b,z)).eventually ((E.cont (b j) z (hi hz)).eventually_ne hj)]
      with p hp
    exact ⟨j,hp⟩
  obtain ⟨U,W,hu,_,hU,hW,h⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hs
  exact mem_of_superset (hu.mem_nhds (hU (mem_singleton _)))
    (fun b hb z hz => interior_subset (h (show (b,z) ∈ U ×ˢ W from ⟨hb,hW hz⟩)))

theorem dense (hj : finrank ℝ V < 2 * Fintype.card J)
    (hi : K ⊆ G) {b : B} (hb : ∀ z ∈ K, E.eval b z ≠ 0) :
    Dense (E.detects (J := J) K) := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨a,ha⟩
  let R : V → J → ℂ := fun z j => -E.eval (a j) z * (E.eval b z)⁻¹
  have hR : DifferentiableOn ℂ R K := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_pi.mpr fun j => ?_
    exact (E.diff (a j) z (hi hz)).neg.mul ((E.diff b z (hi hz)).inv (hb z hz))
  have hd : Dense (R '' K)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    apply lt_of_le_of_lt (hR.dimH_image_le.trans (dimH_mono (subset_univ K)))
    rw [Real.dimH_univ_eq_finrank,complex_card]
    exact_mod_cast hj
  let f := fun (c : J → ℂ) j => a j + c j • b
  have hf : Continuous f := continuous_pi fun j =>
    continuous_const.add ((continuous_apply j).smul continuous_const)
  obtain ⟨c,hc,hc'⟩ := hd.inter_nhds_nonempty ((ho.preimage hf).mem_nhds
    (show (0 : J → ℂ) ∈ f ⁻¹' U from by simpa [f] using ha))
  refine ⟨f c,hc',fun z hz => ?_⟩
  by_contra! he
  apply hc
  refine ⟨z,hz,funext fun j => ?_⟩
  have h := he j
  unfold f at h
  rw [E.perturb _ _ _ _ (hi hz)] at h
  exact (mul_inv_eq_iff_eq_mul₀ (hb z hz)).mpr (neg_eq_of_add_eq_zero_right h)

variable [BaireSpace (J → B)]

theorem generic (hg : IsOpen G) (hj : finrank ℝ V < 2 * Fintype.card J) :
    ∀ᶠ a : J → B in residual _, ∀ z ∈ G, (∃ b, E.eval b z ≠ 0) → ∃ j, E.eval (a j) z ≠ 0 := by
  let := FiniteDimensional.proper ℂ V
  let S (b : B) := {z ∈ G | E.eval b z ≠ 0}
  have ho (b) : IsOpen (S b) := by
    rw [isOpen_iff_mem_nhds]
    exact fun z hz => Filter.inter_mem (hg.mem_nhds hz.1)
      ((E.diff b z hz.1).continuousAt.eventually_ne hz.2)
  obtain ⟨T,ht,he⟩ := isOpen_iUnion_countable S ho
  let := ht.to_subtype
  have h (b : T) : ∀ᶠ a : J → B in residual _, ∀ z ∈ S b.val, ∃ j, E.eval (a j) z ≠ 0 := by
    let := (ho b.val).isLocallyClosed.locallyCompactSpace
    let C := CompactExhaustion.choice (S b.val)
    let K := fun n => Subtype.val '' (C n)
    have hi (n) : K n ⊆ S b.val := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have h' (n) : ∀ᶠ a : J → B in residual _, a ∈ E.detects (K n) := by
      have hs : K n ⊆ G := fun _ hz => (hi n hz).1
      exact eventually_residual.mpr ⟨_,
        (E.isOpen ((C.isCompact n).image continuous_subtypeVal) hs).isGδ,
        E.dense hj hs (b := b.val) (fun _ hz => (hi n hz).2),fun _ hx => hx⟩
    filter_upwards [eventually_countable_forall.mpr h'] with a ha z hz
    obtain ⟨n,hn⟩ := C.exists_mem ⟨z,hz⟩
    exact ha n z ⟨_,hn,rfl⟩
  filter_upwards [eventually_countable_forall.mpr h] with a ha z hz h'
  obtain ⟨b,hb⟩ := h'
  have hx : z ∈ ⋃ i, S i := mem_iUnion.mpr ⟨b,hz,hb⟩
  rw [← he] at hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
  exact ha ⟨i,hi⟩ _ hi'

end Test

end Oka.Stein
