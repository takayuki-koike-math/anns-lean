module

public import ANNSUedaBridge.KernelLinear

/-! # ANNS IV.2.28. Additive sections of the completed structure sheaf. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

abbrev Series (p : C) := ∀ n,R p n

def cut (p : C) (h : m ≤ n) : R p n →+ R p m :=
  (pointTruncate C h p).toAddMonoidHom

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem cut_refl (p : C) (x : R p n) : cut p (le_refl n) x = x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem cut_comp (p : C) (h : k ≤ m) (g : m ≤ n) (x : R p n) :
    cut p h (cut p g x) = cut p (h.trans g) x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def compatible (a : ∀ p : U,Series p.val) : Prop :=
  (∀ n,(jets C n).pred (U := U) (fun p => a p n)) ∧
  ∀ (p : U) m n (h : m ≤ n), cut p.val h (a p n) = a p m

/-- Additive sheaf of the formal completion, with pointwise compatible jets. -/
def completed (C : Set X) : Coeff (fun p : C => Series p) where
  pred := compatible
  res i _ h := ⟨fun n => (jets C n).res i _ (h.1 n),
    fun p => h.2 ⟨p.val,i.le p.property⟩⟩
  locality a h := by
    constructor
    · intro n
      apply (jets C n).locality
      intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact ⟨W,hp,j,hj.1 n⟩
    · intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact hj.2 ⟨p.val,hp⟩
  zero_mem U := ⟨fun n => (jets C n).zero_mem U,fun _ _ _ _ => map_zero _⟩
  add_mem ha hb := ⟨fun n => (jets C n).add_mem (ha.1 n) (hb.1 n),
    fun p m n h => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha.2 p m n h) (hb.2 p m n h))⟩
  neg_mem ha := ⟨fun n => (jets C n).neg_mem (ha.1 n),
    fun p m n h => (map_neg _ _).trans (congrArg Neg.neg (ha.2 p m n h))⟩

def asSection (a : (completed C).group U) : Completed U :=
  ⟨fun n => ⟨fun p => a.val p n,a.property.1 n⟩,
    fun m n h => Subtype.ext (funext fun p => a.property.2 p m n h)⟩

def fromSection (a : Completed U) : (completed C).group U :=
  ⟨fun p n => (a.val n).val p,fun n => (a.val n).property,
    fun p m n h => congrArg (fun s : S U m => s.val p) (a.property m n h)⟩

/-- Identification on every relative open of the reduced center. -/
def sectionIso (U : Opens C) : (completed C).group U ≃+ Completed U where
  toFun := asSection
  invFun := fromSection
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end JetSystem
end
end ANNS.ChapterIV.JetTopology
