module

public import ANNS.ChapterIII.StrictTestGerm

/-! # ANNS III.2.71–72. Agreement of morphisms on the complement of a Cartier divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Coherence IdentityGluing
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

theorem detect_read (h : IsComplexSpace T) (hi : Modules.Invertible J.asModule)
    (s : Sections R.space U)
    (he : ∀ (z : T.space), z ∉ J.support → ∀ (hf : f.val.base z ∈ U)
      (hg : g.val.base z ∈ U), read f s z hf = read g s z hg)
    (hf : f.val.base y ∈ U) (hg : g.val.base y ∈ U) :
    read f s y hf = read g s y hg := by
  let D := (Opens.map f.val.base).obj U ⊓ (Opens.map g.val.base).obj U
  let i : D ⟶ (Opens.map f.val.base).obj U := homOfLE inf_le_left
  let j : D ⟶ (Opens.map g.val.base).obj U := homOfLE inf_le_right
  let t : Sections T.space D :=
    T.space.presheaf.map i.op (f.val.c.app (op U) s) -
    T.space.presheaf.map j.op (g.val.c.app (op U) s)
  have step (z : T.space) (hz : z ∈ D) :
      germAt T hz t = read f s z hz.1 - read g s z hz.2 := by
    unfold t
    rw [map_sub,germAt_res,germAt_res,read_app,read_app]
  apply sub_eq_zero.mp
  rw [← step y (show y ∈ D from ⟨hf,hg⟩)]
  apply detect h hi
  intro z hz
  rw [step]
  exact sub_eq_zero.mpr (he z hz _ _)

theorem separated (k : IsComplexSpace R) (h : IsComplexSpace T)
    (hi : Modules.Invertible J.asModule) (ρ : S ⟶ T)
    [LocallyRingedSpace.IsOpenImmersion ρ.val]
    (hr : J.supportᶜ ⊆ range ρ.val.base) (e : ρ ≫ f = ρ ≫ g) : f = g := by
  let _ : T2Space R.space.toPresheafedSpace := k.hausdorff
  apply read_ext
  · have eq : J.supportᶜ ⊆ {z : T.space | f.val.base z = g.val.base z} := by
      intro z hz
      obtain ⟨p,rfl⟩ := hr hz
      exact congrArg (fun u : S ⟶ R => u.val.base p) e
    have hc := closure_minimal eq
      (isClosed_eq (show Continuous (fun z : T.space => (f.val.base z : R.space)) from
        f.val.base.hom.continuous) g.val.base.hom.continuous)
    exact ConcreteCategory.hom_ext _ _ (fun z => hc (dense h hi z))
  intro U s y hy hy'
  refine detect_read h hi s ?_ hy hy'
  intro z hz
  obtain ⟨p,rfl⟩ := hr hz
  intro hf hg
  apply (openStalk ρ p).injective
  have a := read_congr e s p hf hg
  rw [read_comp,read_comp] at a
  exact a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
