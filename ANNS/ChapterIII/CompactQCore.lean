module

public import ANNS.ChapterIII.QConvexReduction
public import ANNS.ChapterIII.CompactSpacePeaks
public import ANNS.ChapterIII.StrictGermPerturb
public import ANNS.ChapterIII.IsolatedDimension
public import ANNS.ChapterIII.StrongBall

/-! # ANNS III.2.152. A local maximum of a strictly plurisubharmonic function is isolated -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1730000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity

open ComplexTangent Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.Space Set Filter
open scoped ContDiff Topology ComplexOrder
open Oka.Stein
variable {n m k q : ℕ} {s : Strength} {S T : Set (H n)} {f g : H n → ℝ} {z : H n}
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Functions X} {B : Functions Y} {x : X} {u : X → ℝ} {W : Set X}
open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
variable {C : Atlas X} {D : Atlas Y} {a : ComplexGeometry.Chart X} {b : ComplexGeometry.Chart Y}
variable {R : LocRingSpC} {v : R.space → ℝ} {U : Set R.space}
open Potentials Exhaustion
variable {K : Set R.space} {a : IsComplexSpace R}

theorem strong_ball_q (n : ℕ) (r : ℝ) (p : 1 ≤ q) :
    QComplete (OkaSpace.euclidean (euclideanBall n r)) .strong q :=
  ((strong_one_complete _).mpr (strong_ball n r)).mono p

/-- A local obstruction. This only needs a smooth strictly psh germ, and
does not require Steinness, global embeddability, or a compact ambient space. -/
theorem isolated_max {x : R.space} (h : CkStrictAt (base a) 2 v x)
    (hm : IsLocalMax v x) : IsOpen ({x} : Set R.space) := by
  obtain ⟨b,D,u,_,hd,hu,e⟩ := h
  let f := distanceSq (b.j x)
  have hf : ContDiffAt ℝ 2 f (b.j x) :=
    ((distance_smooth (b.j x)).of_le (by simp)).contDiffAt
  obtain ⟨W,hw,hx,δ,hδ,hp⟩ := (hu.2 _ hd).perturb hf
  obtain ⟨t,ht,hs⟩ := exists_between hδ
  let w (y : R.space) := v y + (-t) * f (b.j y)
  have hx0 : f (b.j x) = 0 := (distance_zero _ _).mpr rfl
  have hwx : w x = v x := by simp [w,hx0]
  have hl : PshAt (base a) (Plane.ofReal w) x := by
    refine ⟨b,W,_,hw,hx,hp (-t) (by rwa [abs_neg,abs_of_pos ht]),?_⟩
    filter_upwards [e] with y hy
    change ((v y + -t * f (b.j y) : ℝ) : WithBot ℝ) =
      (u (b.j y) : WithBot ℝ) + ((-t * f (b.j y) : ℝ) : WithBot ℝ)
    rw [hy,WithBot.coe_add,Function.comp_apply]
  have h₀ (y : R.space) : 0 ≤ f (b.j y) := FubiniStudy.sq_nonneg _
  have hm' : ∀ᶠ y in 𝓝 x, v y ≤ v x := hm
  have hw' : IsLocalMax (Plane.ofReal w) x := by
    refine hm'.mono fun y hy ↦ WithBot.coe_le_coe.mpr ?_
    rw [hwx]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr ht.le) (h₀ y))).trans hy
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hyx : y = x := hy
  subst y
  filter_upwards [hl.local_maximum hw',hm',b.base.isOpen.mem_nhds b.mem] with z he hz hb
  have heq : w z = w x := WithBot.coe_injective he
  rw [hwx] at heq
  have hzero : f (b.j z) = 0 := by
    unfold w at heq
    by_contra hne
    linarith only [heq,hz,mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) ((h₀ z).lt_of_ne (Ne.symm hne))]
  have hpt : (⟨z,hb⟩ : b.base) = ⟨x,b.mem⟩ :=
    b.pres.embedding.injective ((distance_zero _ _).mp hzero)
  exact congrArg Subtype.val hpt

theorem compact_finite [CompactSpace R.space] (l : QComplete a .strong 1) :
    (univ : Set R.space).Finite := by
  obtain ⟨v,_,_,h⟩ := (strong_one_complete _).mp l
  have hp : PshOn (base a) (Plane.ofReal v) univ :=
    fun x hx => (CkStrictAt.split (h x hx)).2.1.psh
  have : DiscreteTopology R.space := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    exact isolated_max (h x trivial)
      ((FlatLines.compact_peak hp x).mono fun _ e => le_of_eq (WithBot.coe_injective e))
  exact isCompact_univ.finite (isDiscrete_iff_discreteTopology.mpr inferInstance)

theorem finite_complete (a : IsComplexSpace R) (j : (univ : Set R.space).Finite) :
    QComplete a .strong 1 := by
  let := a.hausdorff
  have : Finite R.space := Set.finite_univ_iff.mp j
  have : CompactSpace R.space := ⟨j.isCompact⟩
  refine (strong_one_complete _).mpr ⟨fun _ => 0,?_,fun _ => isClosed_closure.isCompact,?_⟩
  · intro x _
    obtain ⟨b⟩ := patch_exists a x
    exact ⟨b,univ,fun _ => 0,isOpen_univ,trivial,contDiffOn_const,EventuallyEq.rfl⟩
  intro x _
  obtain ⟨b⟩ := patch_exists a x
  refine ⟨b,univ,distanceSq (b.j x),isOpen_univ,trivial,
    ⟨((distance_smooth _).of_le (by simp)).contDiffOn,fun z _ => distance_strict _ z⟩,?_⟩
  filter_upwards [isOpen_discrete ({x} : Set R.space) |>.mem_nhds rfl] with y hy
  exact ((distance_zero _ _).mpr (congrArg b.j (show y = x from hy))).symm

theorem compact_iff_finite (a : IsComplexSpace R) [CompactSpace R.space] :
    QComplete a .strong 1 ↔ (univ : Set R.space).Finite :=
  ⟨compact_finite,finite_complete a⟩

theorem compact_iff_dim (a : IsComplexSpace R) [CompactSpace R.space] :
    QComplete a .strong 1 ↔ Dimension.dim R ≤ 0 := by
  let := a.hausdorff
  rw [compact_iff_finite]
  constructor
  · intro j
    have : Finite R.space := Set.finite_univ_iff.mp j
    apply iSup_le
    intro x
    exact ((Dimension.zero_iff_isolated a x).mpr (isOpen_discrete _)).le
  intro h
  have d : DiscreteTopology R.space := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    exact (Dimension.zero_iff_isolated a x).mp
      (le_antisymm ((Dimension.local_le R x).trans h) (Dimension.nonneg R x))
  exact isCompact_univ.finite (isDiscrete_iff_discreteTopology.mpr inferInstance)

theorem compact_positive (a : IsComplexSpace R) [CompactSpace R.space]
    (j : 0 < Dimension.dim R) : ¬QComplete a .strong 1 :=
  fun l => j.not_ge ((compact_iff_dim a).mp l)

end ANNS.ChapterIII.QConvexity

