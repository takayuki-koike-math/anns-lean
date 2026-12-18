module

public import Oka.AnalyticRingStalk
public import Oka.PushSections

/-! A section of an arbitrary sheaf of rings can be recovered uniquely from its locally realizable germs. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GermFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y} {U V W : Opens Y} {P Q : Opens X} {x : X}
variable {φ : ∀ x : X, stalk S (f x) →+* stalk R x}

theorem germ_ext {a b : Coeff R P}
    (h : ∀ z : P, germ R z.property a = germ R z.property b) : a = b := by
  choose W w i j e using fun z : P => StalkRing.common (h z)
  exact local_eq (SheafOfModules.unit R) i (fun y hy => ⟨⟨y,hy⟩,w ⟨y,hy⟩⟩) a b e

def Local (v : ∀ z : P, stalk R z.val) : Prop :=
  ∀ z : P, ∃ (Q : Opens X) (i : Q ≤ P), z.val ∈ Q ∧
    ∃ a : Coeff R Q, ∀ y : Q, germ R y.property a = v ⟨y.val,i y.property⟩

theorem glue {v : ∀ z : P, stalk R z.val} (h : Local v) :
    ∃! a : Coeff R P, ∀ z : P, germ R z.property a = v z := by
  choose Q i k s e using h
  have comp : TopCat.Presheaf.IsCompatible R.obj Q s := by
    intro y z
    change ρ R (inf_le_left : Q y ⊓ Q z ≤ Q y) (s y) = ρ R inf_le_right (s z)
    apply germ_ext
    intro t
    rw [StalkRing.restrict,StalkRing.restrict]
    exact (e y ⟨t.val,t.property.1⟩).trans (e z ⟨t.val,t.property.2⟩).symm
  obtain ⟨a,ha,_⟩ := R.existsUnique_gluing' Q P (fun z => homOfLE (i z))
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x,hx⟩,k ⟨x,hx⟩⟩) s comp
  have t (z : P) : germ R z.property a = v z := by
    rw [← StalkRing.restrict R (i z) (k z),show ρ R (i z) a = s z from ha z]
    exact e z ⟨z.val,k z⟩
  exact ⟨a,t,fun b hb => germ_ext fun z => (hb z).trans (t z).symm⟩
end Oka.Grauert.GermFamily
