module

public import Oka.NormalizePredicate

/-! The structure sheaf of local weak values and its continuous evaluations. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}

def sections (A : Functions X) (P : Opens (Branch A)) : Subring (P → ℂ) where
  carrier := {s | Express A s}
  zero_mem' := fun _ => ⟨0,hol_zero.weak,Eventually.of_forall
    fun z _ => (z.eval_hol hol_zero).symm⟩
  one_mem' := fun _ => ⟨1,hol_one.weak,Eventually.of_forall
    fun z _ => (z.eval_hol hol_one).symm⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨f,hf,e⟩ := hs x
    obtain ⟨g,hg,d⟩ := ht x
    refine ⟨_,hf.add hg,?_⟩
    filter_upwards [e,d,near_weak hf,near_weak hg] with z he hd h k hz
    rw [Pi.add_apply,he hz,hd hz,z.eval_add h k]
  mul_mem' := by
    intro s t hs ht x
    obtain ⟨f,hf,e⟩ := hs x
    obtain ⟨g,hg,d⟩ := ht x
    refine ⟨_,hf.mul hg,?_⟩
    filter_upwards [e,d,near_weak hf,near_weak hg] with z he hd h k hz
    rw [Pi.mul_apply,he hz,hd hz,z.eval_mul h k]
  neg_mem' := by
    intro s hs x
    obtain ⟨f,hf,e⟩ := hs x
    refine ⟨_,hf.neg,?_⟩
    filter_upwards [e,near_weak hf] with z he h hz
    rw [Pi.neg_apply,he hz,z.eval_neg h]

variable (A)

def restrict {P Q : Opens (Branch A)} (i : Q ⟶ P) : sections A P →+* sections A Q where
  toFun s := ⟨fun x => s.val ⟨x.val,i.le x.property⟩,
    (predicate A).res i s.val s.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : (Opens (Branch A))ᵒᵖ ⥤ RingCat where
  obj P := RingCat.of (sections A P.unop)
  map i := RingCat.ofHom (restrict A i.unop)
  map_id _ := by ext s p; rfl
  map_comp _ _ := by ext s p; rfl

def sheaf : TopCat.Sheaf RingCat (TopCat.of (Branch A)) :=
  ⟨presheaf A,by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget RingCat)
      (X := TopCat.of (Branch A)) (presheaf A)).mpr
    exact (TopCat.subsheafToTypes (predicate A)).property⟩

def eval {P : Opens (Branch A)} (x : P) : Coeff (sheaf A) P →+* ℂ where
  toFun s := (show sections A P from s).val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def functions : Functions (Branch A) where
  R := sheaf A
  ev x := eval A x
  res _ _ _ := rfl
  ext := by
    intro P s t h
    change (show sections A P from s) = (show sections A P from t)
    exact Subtype.ext (funext h)
  cont := by
    intro P s
    exact Express.cont (show sections A P from s).property
end Oka.Grauert.Normalize
