module

public import ANNSUedaBridge.PicardOpenTrace

/-! # ANNS IV.6.9. From neighborhood Picard groups to cohomology on the support -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

variable {R T : LocRingSpC} {f : T ⟶ R} {U V : Opens R.space} {Z : Set R.space}

/-- Ambient convergent units restricted as an abelian sheaf. -/
abbrev germs (R : LocRingSpC) (Z : Set R.space) :=
  Trace.inv (X := R.space.toTopCat) Z (ambientUnits R)

def traceClass (r : IsComplexSpace R) (h : Z ⊆ (V : Set R.space)) :
    Class (R := R) V →+ Hs (germs R Z) 1 :=
  (Along.theta h (ambientUnits R) 1).comp (fromOpenH r V).symm.toAddMonoidHom

theorem traceClass_shrink (r : IsComplexSpace R) (h : Z ⊆ (U : Set R.space))
    (i : U ≤ V) (p : Class (R := R) V) :
    traceClass r h (pull (nest i) p) = traceClass r (h.trans i) p := by
  obtain ⟨x,rfl⟩ := (fromOpenH r V).surjective p
  rw [fromOpenH_nest]
  change Along.theta h _ _ ((fromOpenH r U).symm _) =
    Along.theta (h.trans i) _ _ ((fromOpenH r V).symm _)
  rw [AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply]
  exact Along.theta_res h (h.trans i) i x

def liftGroup (B : Type) [AddCommGroup B] : B ≃+ ULift.{1} B where
  toFun := ULift.up
  invFun := ULift.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (r : IsComplexSpace R) (e : base f = Z)

def traceCone : Cocone (system f) where
  pt := AddCommGrpCat.of (ULift.{1} (Hs (germs R Z) 1))
  ι := {
    app A := AddCommGrpCat.ofHom ((liftGroup (Hs (germs R Z) 1)).toAddMonoidHom.comp
      (traceClass r (e.ge.trans A.unop.property)))
    naturality := by
      intro A B k
      apply ConcreteCategory.hom_ext
      intro p
      exact congrArg ULift.up (traceClass_shrink r (e.ge.trans B.unop.property)
        (leOfHom k.unop) p) }

/-- The comparison obtained by shrinking open neighborhoods in (303). -/
def traceHom : Germ f →+ Hs (germs R Z) 1 :=
  (liftGroup (Hs (germs R Z) 1)).symm.toAddMonoidHom.comp (colimit.desc _ (traceCone r e)).hom

theorem traceHom_germ (h : base f ⊆ (V : Set R.space)) (p : Class V) :
    traceHom r e (germ h p) = traceClass r (e.ge.trans h) p :=
  congrArg ULift.down (ConcreteCategory.congr_hom
    (colimit.ι_desc (traceCone r e) (op ⟨V,h⟩)) p)

theorem traceHom_fromOpenH (h : base f ⊆ (V : Set R.space)) (x : localH (R := R) V) :
    traceHom r e (germ h (fromOpenH r V x)) = Along.theta (e.ge.trans h) (ambientUnits R) 1 x := by
  rw [traceHom_germ]
  exact congrArg (Along.theta (e.ge.trans h) (ambientUnits R) 1)
    ((fromOpenH r V).symm_apply_apply x)

theorem traceHom_bijective (k : IsCompact Z) : Bijective (traceHom r e) := by
  let _ := r.hausdorff
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    obtain ⟨V,h,q,rfl⟩ := represented p
    obtain ⟨x,rfl⟩ := (fromOpenH r V).surjective q
    rw [traceHom_fromOpenH] at hp
    obtain ⟨U,hu,i,hi⟩ := Along.detects k (ambientUnits R) 1 V (e.ge.trans h) x hp
    rw [← germ_shrink (e.le.trans hu) i,fromOpenH_nest,hi,map_zero,map_zero]
  · intro y
    obtain ⟨V,h,x,rfl⟩ := Along.onto k (ambientUnits R) 1 y
    exact ⟨_,traceHom_fromOpenH r e (e.le.trans h) x⟩

/-- The first isomorphism in (304) for a compact embedded center. -/
def compactTrace (k : IsCompact Z) : Germ f ≃+ Hs (germs R Z) 1 :=
  AddEquiv.ofBijective _ (traceHom_bijective r e k)

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
