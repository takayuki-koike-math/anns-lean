module

public import Oka.LerayConvexity
public import Oka.InfiniteSupportLocus

/-! Choosing a closed discrete family of pairs from infinitely many exceptional fibres, with equality of every section on the reduced support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Leray
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Remmert SupportedFibres
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K : Set X} {L : Set Y} {I : Type}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M : SheafOfModules.{0} R}

theorem closed_pairs [T1Space X] {x y : L → X}
    (hL : Isolated L) (hx : ∀ i, f (x i) = i.val) (hy : ∀ i, f (y i) = i.val) :
    IsClosed (range x ∪ range y) ∧ _root_.IsDiscrete (range x ∪ range y) := by
  apply Convexity.closed_discrete
  intro p
  obtain ⟨V,h,ho,hp⟩ := mem_nhds_iff.mp (hL (f p))
  refine ⟨f ⁻¹' V,ho.preimage f.hom.continuous,hp,?_⟩
  have e (z : L → X) (hz : ∀ i, f (z i) = i.val) :
      ((f ⁻¹' V) ∩ range z).Subsingleton := by
    rintro _ ⟨hu,i,rfl⟩ _ ⟨hv,j,rfl⟩
    have hi : i.val ∈ V := hz i ▸ (show f (z i) ∈ V from hu)
    have hj : j.val ∈ V := hz j ▸ (show f (z j) ∈ V from hv)
    exact congrArg z (Subtype.ext ((h hi i.property).trans (h hj j.property).symm))
  rw [inter_union_distrib_left]
  exact (e x hx).finite.union (e y hy).finite

structure Sequences (A : Functions X) (f : TopCat.of X ⟶ TopCat.of Y) (Z E : Set X)
    (I : Type) where
  left : I → E
  right : I → E
  inj : Function.Injective left
  disjoint : ∀ i, right i ∉ range left
  agree : ∀ i, FibrePairs.Agree A f Z (left i).val (right i).val

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (g : Map A B f) (H : IsStein B)
variable (hz : AnalyticSubset A Z) (hf : IsProperMap (fun x : Z => f x.val))
include a b g H hz hf

theorem choose_pairs (hi : {p | (Z ∩ Fiber f p).Infinite}.Infinite) :
    ∃ E ⊆ Z, IsClosed E ∧ _root_.IsDiscrete E ∧
      ∃ I : Type, Infinite I ∧ Nonempty (Sequences A f Z E I) := by
  have han := FibrePairs.infinite_analytic a b g hz hf
  obtain ⟨L,i,hl,d,hin⟩ := infinite_discrete han.closed
    (fun h => hi (Convexity.finite_compact b H h han))
  choose z h hz' using fun p : L => (FibrePairs.infinite_iff a b g hz hf p).mp (i p.property)
  let x := fun p => (z p).1
  let y := fun p => (z p).2
  have hx (p : L) : f (x p) = p.val := hz' p
  have hy (p : L) : f (y p) = p.val := (h p).1.1.2.symm.trans (hx p)
  let E := range x ∪ range y
  have hE : E ⊆ Z := by
    rintro _ (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (h p).1.1.1.1
    · exact (h p).1.1.1.2
  obtain ⟨hc,hd⟩ := closed_pairs (f := f) (x := x) (y := y) (isolated_of hl d) hx hy
  refine ⟨E,hE,hc,hd,L,infinite_coe_iff.mpr hin,⟨fun p => ⟨x p,Or.inl (mem_range_self p)⟩,
    fun p => ⟨y p,Or.inr (mem_range_self p)⟩,?_,?_,fun p => (h p).1.2⟩⟩
  · intro p q e
    exact Subtype.ext ((hx p).symm.trans
      ((congrArg f (congrArg Subtype.val e)).trans (hx q)))
  · rintro p ⟨q,e⟩
    have he : x q = y p := congrArg Subtype.val e
    have eq : q = p := Subtype.ext ((hx q).symm.trans ((congrArg f he).trans (hy p)))
    subst q
    exact (h p).2 he
end Oka.Grauert.Leray
