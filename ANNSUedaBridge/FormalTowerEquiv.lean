module

public import ANNSUedaBridge.FormalTowerCofinal

/-! # ANNS IV.6.1–4 and IV.6.15. Mutually inverse maps on the pointwise towers -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace FormalPrinciple.Change
namespace Tower
variable {A : Type} [CommRing A] {I D E : Ideal A} {k l m n : ℕ}

variable (h : Refines I D)

def changeRing : Limit I →+* Limit D where
  toFun s := ⟨fun m => at_level h m s,fun _ _ d => compatible h s d⟩
  map_one' := ext fun _ => map_one (at_level h _)
  map_zero' := ext fun _ => map_zero (at_level h _)
  map_add' s t := ext fun _ => map_add (at_level h _) s t
  map_mul' s t := ext fun _ => map_mul (at_level h _) s t

theorem project (s : Limit I) (g : I ^ (n+1) ≤ D ^ (m+1)) :
    level D m (changeRing h s) = factor g (level I n s) :=
  formula h s g

theorem change_of (a : A) : changeRing h (of I a) = of D a := by
  apply ext
  intro k
  rw [project h _ (h k).choose_spec]
  rfl

theorem cancel (v : Refines D I) (a : Limit I) :
    changeRing v (changeRing h a) = a := by
  apply ext
  intro k
  obtain ⟨m,d⟩ := v k
  obtain ⟨n,b⟩ := h m
  rw [project v _ d,project h _ b,through,
    any_level a (b.trans d) (le_refl (I ^ (k+1)))]
  obtain ⟨x,e⟩ := Ideal.Quotient.mk_surjective (level I k a)
  rw [← e]
  rfl

def compare (v : Refines D I) : Limit I ≃+* Limit D where
  __ := changeRing h
  invFun := changeRing v
  left_inv := cancel h v
  right_inv := cancel v h

end Tower
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
