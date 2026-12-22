module

public import ANNS.ChapterIII.KodairaOpenJet

/-! # ANNS III.2.136. All functions on zero-dimensional pieces, including the empty piece -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

open QuotientCoherence (germAt germAt_res)

theorem discrete_of_pure (b : A.Pure 0) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro z
  have h : (b.coord z).source = {z} := by
    ext w
    exact ⟨fun hw => (b.coord z).injOn hw (b.mem z) (Subsingleton.elim _ _),
      fun hw => (show w = z from hw).symm ▸ b.mem z⟩
  exact h ▸ (b.coord z).open_source

theorem value_surj (h : Interpolates L) (e : L.data.Frame T) (hx : x ∈ T) :
    Function.Surjective (value L e hx) := by
  intro c
  let a := germAt A.object (show x ∈ (⊤ : Opens X) from trivial)
      (Ringed.constants A.object.space A.object.scalar ⊤ c)
  obtain ⟨t,ht⟩ := h.jet e hx (Ideal.Quotient.mk _ a)
  have hh := (A.object.germValue_eq_zero x _).mpr
    (show coefficient L e hx t 0 - a ∈ maximal A x from
      (Ideal.pow_le_self (by decide : 2 ≠ 0)) (Ideal.Quotient.eq.mp ht))
  rw [map_sub,sub_eq_zero] at hh
  exact ⟨t,hh.trans (A.object.value_const (U := ⊤) ⟨x,trivial⟩ c)⟩

variable [DiscreteTopology X] (L : HolBundle.Object A 1)

theorem discrete_good (s : ∀ x,L.V x) (x : X) : L.data.Good s x := by
  obtain ⟨i,hi⟩ := L.data.cover x
  apply (L.data.good_iff hi).mpr
  apply (good_const (L.data.read i x (s x))).congr
  rw [nhds_discrete]
  exact (show L.data.read i x (s x) = L.data.read i x (s x) from rfl)

theorem discrete_germ (hx : x ∈ T) (hy : x ∈ V) (u : A.Ring T) (v : A.Ring V)
    (he : u.val ⟨x,hx⟩ = v.val ⟨x,hy⟩) :
    germAt A.object hx u = germAt A.object hy v := by
  let W : Opens X := ⟨{x},isOpen_discrete _⟩
  have h : x ∈ W := rfl
  have ht : W ≤ T := fun y hy => (show y = x from hy).symm ▸ hx
  have hv : W ≤ V := fun y hz => (show y = x from hz).symm ▸ hy
  rw [← germAt_res (R := A.object) ht h,← germAt_res (R := A.object) hv h]
  apply congrArg (germAt A.object h)
  apply Subtype.ext
  funext z
  have hz : z = ⟨x,h⟩ := Subtype.ext z.property
  rw [hz]
  exact he

theorem formula_191_discrete : Interpolates L where
  pair := by
    intro x y T V hne e f hx hy
    rintro ⟨a,b⟩
    let s := fun z => if z = x then e.write z (fun _ => a) else f.write z (fun _ => b)
    refine ⟨ofGood L s (discrete_good L s),Prod.ext ?_ ?_⟩
    · change value L e hx _ = a
      rw [value_eq,inFrame,sectionAt_ofGood]
      simp only [s,ite_true,e.read_write hx]
    · change value L f hy _ = b
      rw [value_eq,inFrame,sectionAt_ofGood]
      simp only [s,ite_eq_right hne.symm,f.read_write hy]
  jet := by
    intro x T e hx w
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨D,hd,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq a
    let u : A.Ring D := f
    let s := fun z => e.write z (fun _ => u.val ⟨x,hd⟩)
    let t := ofGood L s (discrete_good L s)
    refine ⟨t,congrArg (Ideal.Quotient.mk _) ?_⟩
    refine discrete_germ hx hd (readSection L e le_rfl (resM le_top t) 0) u ?_
    rw [read_point,inFrame]
    change e.read x (sectionAt L (ofGood L s _) x) 0 = _
    rw [sectionAt_ofGood]
    exact congrFun (e.read_write hx (fun _ => u.val ⟨x,hd⟩)) 0

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
