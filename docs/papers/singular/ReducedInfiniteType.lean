import ReducedDefiningFunction
import ANNSUeda.NormalComparison
import ANNSUedaBridge.JetLiftReduced

/-!
# From orders of local equations to the formal normal comparison

Supplement to the defining-function conclusion of ANNS IV.8.15.
The conormal and refinement arguments adapt ANNS v0.87.0,
ANNSUeda/{ConormalFrame,NormalComparison,GaugeRigidity,GaugeRefinement}.lean
(Apache-2.0), using reducedness in place of smoothness.
-/

open Set Filter CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal
open Ueda.Manuscript (surfaceCartanCore_from_anns InfiniteTypeOfNormal)
open ANNS.ChapterIV.SmoothCurve

namespace SingularCurveExample
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X]
    {C : Set X} {J K : Type} {Ω Ψ : Set X} {A : System C J Ω} {B : System C K Ψ}

private theorem thin (hC : ReducedAnalyticCurve C) : interior C = ∅ :=
  reduced_curve_empty_interior C hC (surfaceCartanCore_from_anns X).cartier
    (surfaceCartanCore_from_anns X).reduced

/-- Defining equations are conormal frames, so the dual transitions give the normal line. -/
private def extension (A : System C J Ω) : Flat.NeighborhoodPresentation C :=
  ⟨J, A.domain, A.isOpen, A.covers, A.flat⁻¹⟩

open Ueda.Conormal in
private theorem normal_class (hC : ReducedAnalyticCurve C) (ha : A.Order 1) :
    (extension A).centerClass (OrdinaryGluing.ordinaryPicardTheory C) =
      Ordinary.manuscriptNormalClass (presentation C hC) := by
  let D := fun p : C => ((surfaceCartanCore_from_anns X).cartier C hC p).some.toPrincipal
  let f : ∀ i, Frame (E := ℂ × ℂ) C (A.W i) := fun i =>
    Frame.ofRegularRepresentative (A.rep i)
      (fun q => A.generates i q.val ⟨q.val.property, q.property⟩)
      (fun q => cancel_germ (thin hC) A.toCover i q.val q.property)
  let b := framesNaturalBasis f D
  let T : UnitarySheafPresentation C A.domain A.isOpen (moduleSheaf (E := ℂ × ℂ) C) := {
    covers := A.covers
    transition := A.center
    basis := b
    change i j := by
      let V := A.W i ⊓ A.W j
      let c := (OrdinaryGluing.lcUnit C V (A.center.val i j)).val
      refine ⟨c, ?_, ?_⟩
      · intro p
        rw [A.center.toComplex_on _ i j p.val p.property.1 p.property.2]
        rfl
      change sectionRestriction C (homOfLE (show V ≤ A.W i from inf_le_left))
          (b.generator i) = c • sectionRestriction C (homOfLE (show V ≤ A.W j from inf_le_right))
          (b.generator j)
      apply Subtype.ext
      funext p
      let x := p.val.val
      have hi : x ∈ A.domain i := p.property.1
      have hj : x ∈ A.domain j := p.property.2
      change (b.generator i).val ⟨p.val, hi⟩ =
        Ideal.Quotient.mk (ideal C x) (scalar x (A.transition i j x)) •
          (b.generator j).val ⟨p.val, hj⟩
      rw [show b = framesNaturalBasis f D from rfl, framesNaturalBasis_generator,
        framesNaturalBasis_generator]
      exact ((conormal_transition_iff (ideal C x)
        ⟨_, germ_mem A.toCover i x ⟨p.val.property, hi⟩⟩
        ⟨_, germ_mem A.toCover j x ⟨p.val.property, hj⟩⟩ (scalar x (A.transition i j x))).mpr
        (ha i j x ⟨p.val.property, hi, hj⟩)).symm }
  exact (OrdinaryGluing.ordinaryPicardTheory C).flat_represents J A.domain A.isOpen _
    (T.normalPresentation (Iso.refl _) D)

/-- The paper uses reciprocal Cartier frames. The completed comparison cocycle
times the paper's divisor cocycle is the flat normal cocycle. -/
private theorem completed_product (A : System C J Ω) (h : interior C = ∅) :
    (show Cech.Cocycle (E := ℂ × ℂ) C A.toCover.centerOpens from (A.ueda h).completed C) *
      A.toCover.cartierCocycle h =
      flatFormalCocycle C A.domain A.isOpen (A.center⁻¹) := by
  apply Subtype.ext
  funext i j
  apply Units.ext
  apply Subtype.ext
  funext n
  apply Subtype.ext
  funext p
  let r := A.toCover.overlapPoint i j p
  let q := Ideal.Quotient.mk (ideal C p.val.val ^ (n + 1))
  let t := circleGerm C p.val (A.center.val i j p)
  let g := (A.ueda h).coefficient i j p.val.val p.property
  let u : (Stalk p.val.val)ˣ := A.toCover.generatorRatio i j r
  have he : (u : Stalk p.val.val) = g * (t : Stalk p.val.val) := by
    apply A.toCover.generatorRatio_unique h i j r
    rw [mul_assoc]
    exact A.comparison_relation h i j p.val.val p.property
  change q g * q u⁻¹.val = q (circleGerm C p.val ((A.center.val i j p)⁻¹)).val
  rw [map_inv, ← map_mul]
  apply congrArg q
  change g * u⁻¹.val = t⁻¹.val
  calc
    _ = t⁻¹.val * (u.val * u⁻¹.val) := by rw [he, ← mul_assoc, mul_left_comm, t.inv_mul, mul_one]
    _ = _ := by rw [u.mul_inv, mul_one]

private theorem classes (A : System C J Ω) (h : interior C = ∅) :
    (A.ueda h).formalClass A.covers * A.toCover.cartierClass h =
      (extension A).formalClass := by
  let f := Cech.toPicardHom (E := ℂ × ℂ) C A.toCover.centerOpens A.toCover.center_covers
  let d := Cech.classOf (E := ℂ × ℂ) C A.toCover.centerOpens
  let v : Cech.Cocycle (E := ℂ × ℂ) C A.toCover.centerOpens := (A.ueda h).completed C
  change f (d v) * f (d (A.toCover.cartierCocycle h)) =
    f (d (flatFormalCocycle C A.domain A.isOpen (A.center⁻¹)))
  rw [← map_mul, ← map_mul, ← completed_product A h]

/-- The ANNS prescribed first jet and the paper's arbitrary flat extension
give the same infinite-type condition, also at singular points. -/
theorem fixedSystem_iff (hC : ReducedAnalyticCurve C) (hc : IsCompact C) (ha : A.Order 1) :
    A.Infinite ↔ InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier
      (surfaceCartanCore_from_anns X).reduced
      (OrdinaryGluing.ordinaryPicardTheory C) (presentation C hC) := by
  let h := thin hC
  let L : Ordinary.ExtensionOf (OrdinaryGluing.ordinaryPicardTheory C)
      (Ordinary.manuscriptNormalClass (presentation C hC)) := ⟨extension A, normal_class hC ha⟩
  rw [← System.formal_iff_attains hC hc h ha,
    Manuscript.infiniteTypeOfNormal_iff_arbitrary C hC _ _ _ _
      Normalization.compactReducedNormRigidity_proved hc L,
    Manuscript.infiniteType_iff_any_atlas C hC _ _ A.toCover h L.val]
  change _ ↔ _ = (extension A).formalClass
  rw [← classes A h]
  exact ⟨fun e => by rw [e, one_mul], fun e => mul_right_cancel (e.symm.trans (one_mul _).symm)⟩

/-- Each order may start on a different cover. The ratio of two unitary first
jets has locally constant restriction to the compact reduced curve. -/
private theorem local_ratio (hC : ReducedAnalyticCurve C) (hc : IsCompact C)
    (ha : A.Order 1) (hb : B.Order 1) {L : Type}
    (R : Main.CommonUnitRefinement B.toCover A.toCover L) (p : C) :
    ∃ (i : L) (V : Set X), IsOpen V ∧ p.val ∈ V ∧ V ⊆ R.domain i ∧
      ∀ y ∈ C ∩ V, R.coefficient i y = R.coefficient i p := by
  have lc : ∀ i, IsLocallyConstant (fun x : ↥(C ∩ R.domain i) => R.coefficient i x) := by
    apply Normalization.compactReducedNormRigidity_proved C hC hc
      L R.domain R.isOpen R.covers R.coefficient
    · exact fun i _ hx => ⟨_, R.isOpen i, hx.2, _, R.holomorphic i, fun _ _ => rfl⟩
    intro i j x hi hj
    have e := congrArg norm (Gauge.comparison R (thin hC) hb ha i j x ⟨hi.1, hi.2, hj.2⟩)
    rw [norm_mul, norm_mul, B.unit_norm _ _ _ ⟨R.in_source i hi.2, R.in_source j hj.2⟩,
      A.unit_norm _ _ _ ⟨R.in_target i hi.2, R.in_target j hj.2⟩, mul_one, one_mul] at e
    exact e
  obtain ⟨i, hi⟩ := mem_iUnion.mp (R.covers p.property)
  obtain ⟨U, hu, he⟩ := isOpen_induced_iff.mp ((lc i).isOpen_fiber (R.coefficient i p))
  have hx : (⟨p.val, p.property, hi⟩ : ↥(C ∩ R.domain i)) ∈
      (Subtype.val : ↥(C ∩ R.domain i) → X) ⁻¹' U := by rw [he]; rfl
  refine ⟨i, U ∩ R.domain i, hu.inter (R.isOpen i), ⟨hx, hi⟩, inter_subset_right, ?_⟩
  intro y hy
  have h : (⟨y, hy.1, hy.2.2⟩ : ↥(C ∩ R.domain i)) ∈
      (Subtype.val : ↥(C ∩ R.domain i) → X) ⁻¹' U := hy.2.1
  rw [he] at h
  exact h

private theorem align (hC : ReducedAnalyticCurve C) (hc : IsCompact C)
    (ha : A.Order 1) (hb : B.Order 1) : ∃ L : Type, Nonempty (Change A B L) := by
  classical
  obtain ⟨_, ⟨R⟩⟩ := B.toCover.exists_finite_commonUnitRefinement A.toCover hc
  choose k V ho hx hi he using local_ratio hC hc ha hb R
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover V ho
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  let W := fun i : t => V i.val
  let r := fun i : t => k i.val
  let c := fun i : t => R.coefficient (r i) i.val
  have hw : C ⊆ ⋃ i, W i := by
    intro x h
    obtain ⟨y, e⟩ := mem_iUnion.mp (ht h)
    obtain ⟨hy, hyx⟩ := mem_iUnion.mp e
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyx⟩
  let P := fun i j x =>
    c i * B.transition (R.source (r i)) (R.source (r j)) x =
      A.transition (R.target (r i)) (R.target (r j)) x * c j
  have heq : ∀ i j, ∀ᶠ x in 𝓝ˢ (C ∩ (W i ∩ W j)), P i j x := by
    intro i j
    rw [eventually_nhdsSet_iff_forall]
    intro x h
    have hit := hi i.val h.2.1
    have hjt := hi j.val h.2.2
    have eq := Gauge.comparison R (thin hC) hb ha (r i) (r j) x ⟨h.1, hit, hjt⟩
    rw [he i.val x ⟨h.1, h.2.1⟩, he j.val x ⟨h.1, h.2.2⟩] at eq
    filter_upwards [A.eventually_transition _ _ x ⟨R.in_target (r i) hit, R.in_target (r j) hjt⟩,
      B.eventually_transition _ _ x ⟨R.in_source (r i) hit, R.in_source (r j) hjt⟩] with y ey fy
    unfold P
    rw [ey, fy]
    exact eq
  obtain ⟨U, hu, hsub, hcov, law⟩ := finite_open_gluing_of_eventual_equalities C hc W
    (fun i => ho i.val) hw P heq
  exact ⟨t, ⟨⟨U, hu, hcov, fun i => R.target (r i), fun i => R.source (r i),
    fun i => (hsub i).trans ((hi i.val).trans (R.in_target _)),
    fun i => (hsub i).trans ((hi i.val).trans (R.in_source _)),
    c, fun i => R.nonzero _ _ (hi i.val (hx i.val)),
    fun i x h => Gauge.first R (r i) (c i) (ho i.val) (hi i.val) (he i.val) x
      ⟨h.1, hsub i h.2⟩, law⟩⟩⟩

/-- Infinite type with no prescribed system gives the paper's hypothesis.
The proof uses only reducedness and compactness of the curve. -/
theorem ofOrders (hC : ReducedAnalyticCurve C) (hc : IsCompact C) (hi : InfiniteType C) :
    InfiniteTypeOfNormal C hC (surfaceCartanCore_from_anns X).cartier
      (surfaceCartanCore_from_anns X).reduced
      (OrdinaryGluing.ordinaryPicardTheory C) (presentation C hC) := by
  obtain ⟨J, Ω, A, ha⟩ := hi 0
  apply (fixedSystem_iff hC hc ha).mp
  intro n
  obtain ⟨_, _, B, hb⟩ := hi n
  obtain ⟨K, ⟨F⟩⟩ := align hC hc ha (hb.mono (Nat.succ_pos n))
  exact ⟨K, _, F.system, F.left, F.aligned, F.order hb⟩

/-- The defining-function conclusion with the ANNS infinite-type hypothesis. -/
theorem definingFunctionOfOrders (C : Set X) (hC : ReducedAnalyticCurve C)
    (hc : IsCompact C) (hk : IsConnected C)
    (hN : letI := (OrdinaryGluing.ordinaryPicardTheory C).group
      Ordinary.manuscriptNormalClass (presentation C hC) = 1)
    (hi : InfiniteType C) :
    ∃ F : Main.DivisorDiscMap (ℂ × ℂ) X C 1, ∀ p (hp : p ∈ C),
      Ideal.span {(Main.scalarPointGerm F.domain F.isOpen F.toFun F.holomorphic p
        (F.contains hp))} = centerStalkIdeal 𝓘(ℂ, ℂ × ℂ) C p :=
  definingFunction C hC hc hk hN (ofOrders hC hc hi)

#print axioms SingularCurveExample.fixedSystem_iff
#print axioms SingularCurveExample.ofOrders
#print axioms SingularCurveExample.definingFunctionOfOrders

end
end SingularCurveExample
