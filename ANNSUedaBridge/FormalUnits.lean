module

public import ANNSUedaBridge.FiniteUnits

/-! # ANNS IV.6.9. The formal unit sheaf by compatible sections in all orders. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology Line.InfinitesimalLayer
namespace FormalCoefficient
variable {U V : Opens C} {m n : ℕ}

abbrev Fiber (p : C) := ∀ n,JetUnit p n

def reduce (p : C) (h : m ≤ n) : JetUnit p n →+ JetUnit p m where
  toFun u := Additive.ofMul (Units.map (pointTruncate C h p).toMonoidHom u.toMul)
  map_zero' := Additive.toMul.injective (Units.ext (map_one (pointTruncate C h p)))
  map_add' a b := Additive.toMul.injective (Units.ext
    (map_mul (pointTruncate C h p) a.toMul.val b.toMul.val))

def Formal (a : ∀ p : U,Fiber p.val) : Prop :=
  (∀ n,(jetUnits C n).pred (U := U) (fun p => a p n)) ∧
  ∀ (p : U) m n (h : m ≤ n), reduce p.val h (a p n) = a p m

def system (C : Set X) : Coeff (fun p : C => Fiber p) where
  pred := Formal
  res i a h := ⟨fun n => (jetUnits C n).res i _ (h.1 n),
    fun p => h.2 ⟨p.val,i.le p.property⟩⟩
  locality a h := by
    constructor
    · intro n
      apply (jetUnits C n).locality
      intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact ⟨W,hp,j,hj.1 n⟩
    · intro p
      obtain ⟨W,hp,j,hj⟩ := h p
      exact hj.2 ⟨p.val,hp⟩
  zero_mem U := ⟨fun n => (jetUnits C n).zero_mem U,fun _ _ _ _ => map_zero _⟩
  add_mem ha hb := ⟨fun n => (jetUnits C n).add_mem (ha.1 n) (hb.1 n),
    fun p m n h => (map_add _ _ _).trans (congrArg₂ (· + ·) (ha.2 p m n h) (hb.2 p m n h))⟩
  neg_mem ha := ⟨fun n => (jetUnits C n).neg_mem (ha.1 n),
    fun p m n h => (map_neg _ _).trans (congrArg Neg.neg (ha.2 p m n h))⟩

abbrev Completed (U : Opens C) := Completion (E := ℂ × ℂ) C U

def component (s : (system C).group U) (n : ℕ) : (jetUnits C n).group U :=
  ⟨fun p => s.val p n,s.property.1 n⟩

def asSection (s : (system C).group U) : Completed U :=
  ⟨fun n => (toUnit (component s n)).val,by
    intro m n h
    apply Subtype.ext
    funext p
    exact congrArg (fun a : JetUnit p.val m => a.toMul.val) (s.property.2 p m n h)⟩

def pack (s : (system C).group U) : (Completed U)ˣ :=
  Units.mkOfMulEqOne (asSection s) (asSection (-s)) (by
    apply Subtype.ext
    funext n
    exact (toUnit (component s n)).val_inv)

def unpack (u : (Completed U)ˣ) : (system C).group U := by
  refine ⟨fun p n => Additive.ofMul (Cech.pointUnit C u n p),fun n => ?_,?_⟩
  · exact ⟨(u.val.val n).property,(u.inv.val n).property⟩
  intro p m n h
  exact Additive.toMul.injective (Units.ext
    (congrArg (fun s : S U m => s.val p) (u.val.property m n h)))

def completedEquiv (U : Opens C) : (system C).group U ≃+ Additive (Completed U)ˣ where
  toFun a := Additive.ofMul (pack a)
  invFun a := unpack a.toMul
  left_inv _ := Subtype.ext (funext (fun _ => funext (fun _ =>
    Additive.toMul.injective (Units.ext rfl))))
  right_inv _ := Additive.toMul.injective (Units.ext rfl)
  map_add' _ _ := Additive.toMul.injective (Units.ext rfl)

end FormalCoefficient

end
end ANNS.ChapterIV.SmoothCurve
