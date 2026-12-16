module

public import Oka.Commutator
public import Oka.Brick

/-! A single transverse integration path for every parameter in a pair of compact pieces. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex MeasureTheory
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]


variable {K A B L U : Set V} {z : V → ℂ} {e : V}

structure Plate (P : PathData V) (A B U : Set V) : Prop where
  plus : ∀ p ∈ A, 0 ≤ (P.z p).im
  minus : ∀ p ∈ B, (P.z p).im ≤ 0
  edgeA : ∀ p ∈ A, (P.z p).im = 0 → p ∈ B
  edgeB : ∀ p ∈ B, (P.z p).im = 0 → p ∈ A
  between : ∀ p ∈ A ∩ B, (P.z p).re ∈ Ioo P.a P.b
  strip : ∀ p ∈ A ∪ B, ∀ t ∈ P.J, P.path p t ∈ U

def Straight (z : V → ℂ) := ∀ (x y : V) (u v : ℝ), u+v=1 →
  z (u • x + v • y) = u • z x + v • z y

def SlicePair (A B : Set V) : Prop :=
  ∀ U : Set V, IsOpen U → A ∩ B ⊆ U → ∃ P : PathData V, Straight P.z ∧ Plate P A B U

omit [FiniteDimensional ℂ V] in
theorem pair_slice (hK : IsCompact K) (hz : ∀ p, AnalyticAt ℂ z p)
    (haff : Straight z) (hre : ∀ p t, z (shifted e z p t) = t)
    (hne : (cut K z).Nonempty) (hC : Convex ℝ (cut K z))
    (hm : ∀ p ∈ K, ∀ q ∈ cut K z, shifted e z p (z q) ∈ cut K z) :
    SlicePair (above K z) (below K z) := by
  intro U ho hU
  rw [cut_eq] at hU
  have hz' : Continuous z := continuous_iff_continuousAt.mpr (fun x => (hz x).continuousAt)
  have hs : IsCompact (cut K z) := hK.inter_right
    (isClosed_eq (continuous_im.comp hz') continuous_const)
  let w := fun p => (z p).re
  have hw : ContinuousOn w (cut K z) := (continuous_re.comp hz').continuousOn
  obtain ⟨u,hu,humin⟩ := hs.exists_isMinOn hne hw
  obtain ⟨v,hv,hvmax⟩ := hs.exists_isMaxOn hne hw
  let s := {t : ℝ | ∀ p ∈ K, shifted e z p t ∈ U}
  have hu' : ∀ t ∈ Icc (w u) (w v), s ∈ 𝓝 t := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := hC.isPreconnected.intermediate_value hu hv hw ht
    have he : (w q : ℂ) = z q := Complex.ext rfl hq.2.symm
    apply tube (P := fun t : ℝ => fun p => shifted e z p t ∈ U) hK
    intro p hp
    have hc : Continuous (fun y : ℝ × V => shifted e z y.2 y.1) :=
      continuous_snd.add (((continuous_ofReal.comp continuous_fst).sub
        (hz'.comp continuous_snd)).smul continuous_const)
    have ha := hU (hm p hp q hq)
    rw [← he] at ha
    exact hc.continuousAt.tendsto.eventually (ho.mem_nhds ha)
  obtain ⟨l,r,hl,hr,hsub⟩ := wider (humin hv) hu'
  let P : PathData V := ⟨e,z,hz,hre,l,r,((hl.trans_le (humin hv)).trans hr).le⟩
  refine ⟨P,haff,fun _ hp => hp.2,fun _ hp => hp.2,fun _ hp h => ⟨hp.1,h.le⟩,
    fun _ hp h => ⟨hp.1,h.ge⟩,?_,?_⟩
  · rw [cut_eq]
    exact fun p hp => ⟨hl.trans_le (humin hp),(hvmax hp).trans_lt hr⟩
  · exact fun p hp t ht => hsub ht p (hp.elim And.left And.left)

namespace PathData
variable {P : PathData V}

abbrev Stable (P : PathData V) (U : Set V) :=
  ∀ p ∈ U, ∀ t ∈ P.J, P.path p t ∈ U

omit [FiniteDimensional ℂ V] in
theorem stable_near (h : Plate P A B L) (hl : A ∩ B ⊆ L)
    (hU : ∀ x ∈ L, U ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ A ∩ B ⊆ W ∧ Plate P A B W ∧ P.Stable W ∧ W ⊆ U := by
  let W := {x | x ∈ interior U ∧ ∀ t ∈ P.J, P.path x t ∈ interior U}
  have hi : L ⊆ interior U := fun x hx => mem_interior_iff_mem_nhds.mpr (hU x hx)
  have hp (p) (hp : p ∈ A ∪ B) (t) (ht : t ∈ P.J) : P.path p t ∈ W :=
    ⟨hi (h.strip p hp t ht),fun u hu => by rw [P.repeat_path]; exact hi (h.strip p hp u hu)⟩
  refine ⟨W,?_,fun x hx => ⟨hi (hl hx),fun t ht => hi (h.strip x (.inl hx.1) t ht)⟩,
    ⟨h.plus,h.minus,h.edgeA,h.edgeB,h.between,hp⟩,?_,fun _ hx => interior_subset hx.1⟩
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    refine inter_mem (isOpen_interior.mem_nhds hx.1)
      (t := {y | ∀ t ∈ P.J, P.path y t ∈ interior U}) ?_
    change ∀ᶠ y in 𝓝 x, ∀ t ∈ P.J, P.path y t ∈ interior U
    apply tube isCompact_Icc
    exact fun t ht => P.path_cont.continuousAt.tendsto.eventually
      (isOpen_interior.mem_nhds (hx.2 t ht))
  · intro x hx t ht
    exact ⟨hx.2 t ht,fun u hu => by rw [P.repeat_path]; exact hx.2 u hu⟩

omit [FiniteDimensional ℂ V] in
theorem Plate_mono (h : Plate P A B L) (hL : L ⊆ U) : Plate P A B U :=
  ⟨h.plus,h.minus,h.edgeA,h.edgeB,h.between,fun p hp t ht => hL (h.strip p hp t ht)⟩

end PathData


variable {P : PathData V}

omit [FiniteDimensional ℂ V] in
theorem Plate.compact_stage (h : Plate P A B U) (hk : IsCompact (A ∪ B))
    (hc : Convex ℝ (A ∪ B)) (hz : Straight P.z) :
    ∃ L, IsCompact L ∧ Convex ℝ L ∧ A ∩ B ⊆ L ∧ L ⊆ U ∧ Plate P A B L ∧ P.Stable L := by
  let T := fun x : V × ℝ => P.path x.1 x.2
  let L := T '' ((A ∪ B) ×ˢ P.J)
  have hh (p : V) (hp : p ∈ A ∪ B) (s : ℝ) (hs : s ∈ P.J) : P.path p s ∈ L :=
    ⟨(p,s),⟨hp,hs⟩,rfl⟩
  refine ⟨L,(hk.prod isCompact_Icc).image P.path_cont,?_,?_,?_,
    ⟨h.plus,h.minus,h.edgeA,h.edgeB,h.between,hh⟩,?_⟩
  · rintro _ ⟨⟨p,s⟩,⟨hp,hs⟩,rfl⟩ _ ⟨⟨q,t⟩,⟨hq,ht⟩,rfl⟩ a b ha hb hab
    refine ⟨(a • p + b • q,a • s + b • t),⟨hc hp hq ha hb hab,
      convex_Icc _ _ hs ht ha hb hab⟩,?_⟩
    dsimp only [T,PathData.path,shifted]
    rw [hz _ _ _ _ hab]
    simp only [smul_eq_mul,ofReal_add,ofReal_mul,smul_add,Complex.real_smul,
      ← smul_assoc]
    module
  · intro p hp
    have he : ((P.z p).re : ℂ) = P.z p :=
      Complex.ext rfl (le_antisymm (h.plus _ hp.1) (h.minus _ hp.2))
    have hx := hh p (.inl hp.1) (P.z p).re (Ioo_subset_Icc_self (h.between p hp))
    simpa [PathData.path,shifted,he] using hx
  · rintro _ ⟨q,⟨hq,ht⟩,rfl⟩
    exact h.strip _ hq _ ht
  · rintro _ ⟨q,⟨hq,_⟩,rfl⟩ t ht
    dsimp only [T]
    rw [P.repeat_path]
    exact hh _ hq t ht

end Oka.Cartan
