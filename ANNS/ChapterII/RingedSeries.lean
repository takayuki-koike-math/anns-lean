module

public import ANNS.ChapterII.RingedAnalytic

/-! # II.3.98. The actual stalk at a point of a plane domain is ℂ{z} -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open ANNS.HolomorphicGerm Functions Filter Topology
open scoped Manifold Classical

namespace Origin
variable {Ω : Opens ℂ} {x : Ω} {U V : Opens (TopCat.of Ω)}

theorem injective (x : Ω) : Function.Injective (toAnalytic x) := by
  intro a b h
  obtain ⟨U,hu,s,rfl⟩ := (holomorphic Ω).presheaf.exists_germ_eq a
  obtain ⟨V,hv,t,rfl⟩ := (holomorphic Ω).presheaf.exists_germ_eq b
  rw [toAnalytic_germ,toAnalytic_germ,germ_eq] at h
  obtain ⟨D,hD,ho,hd⟩ := eventually_nhds_iff.mp h
  let W : Opens (TopCat.of Ω) := U ⊓ V ⊓
    ⟨Subtype.val ⁻¹' D,ho.preimage continuous_subtypeVal⟩
  let i : W ⟶ U := homOfLE (inf_le_left.trans inf_le_left)
  let j : W ⟶ V := homOfLE (inf_le_left.trans inf_le_right)
  apply (holomorphic Ω).presheaf.germ_ext W ⟨⟨hu,hv⟩,hd⟩ i j
  apply Subtype.ext
  funext y
  exact (ambient_apply s ⟨y.val,i.le y.property⟩).symm.trans
    ((hD _ y.property.2).trans (ambient_apply t ⟨y.val,j.le y.property⟩))

theorem surjective (x : Ω) : Function.Surjective (toAnalytic x) := by
  intro a
  obtain ⟨g,hg,rfl⟩ := ANNS.HolomorphicGerm.represent a
  obtain ⟨D,hD,ho,hd⟩ := eventually_nhds_iff.mp hg.eventually_analyticAt
  let V : Opens (TopCat.of Ω) := ⟨Subtype.val ⁻¹' D,ho.preimage continuous_subtypeVal⟩
  let s : (holomorphic Ω).ring V :=
    ⟨fun y ↦ g y.val.val, TopCat.PrelocalPredicate.sheafifyOf
      (P := (holomorphic Ω).represents) (U := V) ⟨fun y ↦ g y.val,fun y ↦
        ⟨(good_iff g y.val).mpr ((hD _ y.property).differentiableAt),rfl⟩⟩⟩
  exact ⟨_, (toAnalytic_germ (U := V) (x := x) hd s).trans
    ((germ_eq _ _).mpr (ambient_ext hd s (fun _ ↦ rfl)))⟩

def analyticEquiv (x : Ω) : (holomorphic Ω).presheaf.stalk x ≃+* O x.val :=
  RingEquiv.ofBijective (toAnalytic x).hom ⟨injective x,surjective x⟩

def seriesEquiv (x : Ω) : (holomorphic Ω).presheaf.stalk x ≃+* convergent :=
  (analyticEquiv x).trans (taylorEquiv x.val)

theorem evaluation (x : Ω) (a : (holomorphic Ω).presheaf.stalk x) :
    ANNS.HolomorphicGerm.value x.val (analyticEquiv x a) = (holomorphic Ω).eval x a := by
  obtain ⟨U,hx,s,rfl⟩ := (holomorphic Ω).presheaf.exists_germ_eq a
  change ANNS.HolomorphicGerm.value _ (toAnalytic x _) = _
  rw [toAnalytic_germ,value_germ,eval_germ]
  exact ambient_apply s ⟨x,hx⟩

end Origin
end ANNS.ChapterII.Ringed
