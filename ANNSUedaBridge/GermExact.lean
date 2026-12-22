module

public import ANNSUedaBridge.GermKernel

/-! # ANNS IV.6.10. The exactness statement in degree one, proved with Čech representatives. -/

@[expose] public section
open Set Function CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
namespace ANNS.ChapterIV.GermCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
attribute [local instance] has_ext
variable {Y : Type} [TopologicalSpace Y]
    {E B : Y → Type} [∀ p, AddCommGroup (E p)] [∀ p, AddCommGroup (B p)]
    {I J K : Type}

namespace Coeff
variable {P : Coeff E} {Q : Coeff B}
    (f : ∀ p,E p →+ B p)
    (hf : ∀ {W : Opens Y} {a : (p : W) → E p.val}, P.pred a →
      Q.pred (fun p => f p.val (a p)))

variable {R : Coeff E}
    (hi : ∀ {W : Opens Y} {a : (p : W) → E p.val}, R.pred a → P.pred a)

include hi in
def inclusion : R.HOne →+ P.HOne :=
  R.induce P (fun _ => AddMonoidHom.id _) hi

theorem inclusion_class {T : I → Opens Y} (c : Cycle R T) (d : Cycle P T)
    (h : ∀ i j p (a : p ∈ T i) (b : p ∈ T j), c.val i j p a b = d.val i j p a b) :
    inclusion (R := R) (P := P) hi c.cohomology = d.cohomology :=
  c.induce d (fun _ => AddMonoidHom.id _) hi h

variable (hR : ∀ {W : Opens Y} {a : (p : W) → E p.val},
    R.pred a ↔ P.pred a ∧ ∀ p : W,f p.val (a p) = 0)

include hR in
theorem zero_iff_lift (hl : LocalLift P Q f) (x : P.HOne) :
    P.induce Q f hf x = 0 ↔ ∃ y : R.HOne, inclusion (P := P) (R := R) hi y = x := by
  constructor
  · obtain ⟨I,T,c,rfl⟩ := Cycle.represents x
    intro h
    obtain ⟨V,d,hd,hz⟩ := adjust_to_kernel f hf hl c h
    let a : Cycle R V := {
      total := d.total
      val := d.val
      regular := fun i j => hR.mpr ⟨d.regular i j,fun p => hz i j _ p.property.1 p.property.2⟩
      add := d.add }
    exact ⟨a.cohomology,(inclusion_class hi a d (fun _ _ _ _ _ => rfl)).trans hd⟩
  rintro ⟨y,rfl⟩
  obtain ⟨I,T,c,rfl⟩ := Cycle.represents y
  let a : Cycle P T := {
    total := c.total
    val := c.val
    regular := fun i j => hi (c.regular i j)
    add := c.add }
  rw [inclusion_class hi c a (fun _ _ _ _ _ => rfl),
    a.induce (a.transform Q f hf) f hf (fun _ _ _ _ _ => rfl)]
  apply (a.transform Q f hf).zero_iff.mpr
  refine ⟨fun _ => 0,?_⟩
  intro i j p h k
  change f p (c.val i j p h k) = 0 - 0
  rw [sub_zero]
  exact (hR.mp (c.regular i j)).2 ⟨p,h,k⟩

end Coeff

end
end ANNS.ChapterIV.GermCohomology
