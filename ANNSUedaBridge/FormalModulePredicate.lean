module

public import ANNSUedaBridge.FormalModuleStalk

/-! # ANNS IV.2.19. The sheaf condition for a compatible family, with a neighborhood allowed to depend on the order -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

abbrev Value (J : DefiningIdeal R) (M : Sh R) (p : C) :=
  AdicCompletion (J.atPoint p.val) (At M p.val)

abbrev Family (J : DefiningIdeal R) (M : Sh R) (U : Opens C) :=
  ∀ p : U, Value J M p.val

/-- A compatible sequence at each point. Regularity is imposed at each
finite order. We do not assert that the stalk of the limit is the
completion of the stalk. -/
def Regular (J : DefiningIdeal R) (M : Sh R) (f : Family J M U) : Prop :=
  ∀ (p : U) (n : ℕ), ∃ (B : Opens R.space) (s : Coherence.Sec M B),
    p.val.val ∈ B ∧ ∀ᶠ y in 𝓝 p.val, ∀ (h : y ∈ U) (b : y.val ∈ B),
      trunc (J.atPoint y.val) (At M y.val) n (f ⟨y,h⟩) =
        reduce (J.atPoint y.val) (At M y.val) n (atGerm M b s)

def predicate (J : DefiningIdeal R) (M : Sh R) (C : Set R.space) :
    TopCat.LocalPredicate (X:=TopCat.of C) (fun p : C => Value J M p) where
  pred := Regular J M
  res := by
    intro U V i f h p n
    obtain ⟨B,s,b,t⟩ := h ⟨p.val,i.le p.property⟩ n
    refine ⟨B,s,b,?_⟩
    filter_upwards [t] with y hy
    exact fun u => hy (i.le u)
  locality := by
    intro U f h p n
    obtain ⟨V,v,i,r⟩ := h p
    obtain ⟨B,s,b,t⟩ := r ⟨p.val,v⟩ n
    refine ⟨B,s,b,?_⟩
    filter_upwards [t,V.isOpen.mem_nhds v] with y hy hv
    exact fun _ => hy hv

theorem regular_zero (J : DefiningIdeal R) (M : Sh R) (U : Opens C) :
    Regular J M (U := U) 0 := by
  intro p n
  refine ⟨⊤,0,trivial,Eventually.of_forall ?_⟩
  intro y h b
  change trunc _ _ _ 0 = _
  rw [map_zero,map_zero,map_zero]

theorem Regular.add {f g : Family J M U} (h : Regular J M f) (k : Regular J M g) :
    Regular J M (f+g) := by
  intro p n
  obtain ⟨A,s,a,e⟩ := h p n
  obtain ⟨B,t,b,d⟩ := k p n
  refine ⟨A ⊓ B,Coherence.cut M inf_le_left s + Coherence.cut M inf_le_right t,⟨a,b⟩,?_⟩
  filter_upwards [e,d] with y u v
  intro i j
  rw [Pi.add_apply,map_add,u i j.1,v i j.2,map_add,atGerm_cut,atGerm_cut,map_add]

def coefficient (J : DefiningIdeal R) (p : U) :
    Model.Sec J U →+* AdicCompletion (J.atPoint p.val.val) (LocalRing R p.val.val) :=
  (Tower.identify _).symm.toRingHom.comp
    { toFun := fun a => a.val p
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }

scoped instance familyModule (J : DefiningIdeal R) (M : Sh R) (U : Opens C) :
    Module (Model.Sec J U) (Family J M U) :=
  letI (p : U) : Module (Model.Sec J U) (Value J M p.val) :=
    Module.compHom _ (coefficient J p)
  inferInstanceAs (Module (Model.Sec J U) (∀ p : U, Value J M p.val))

theorem Regular.smul {f : Family J M U} (h : Regular J M f) (a : Model.Sec J U) :
    Regular J M (a • f) := by
  intro p n
  obtain ⟨A,r,c,e⟩ := a.property p n
  obtain ⟨B,s,b,d⟩ := h p n
  refine ⟨A ⊓ B,R.space.presheaf.map (homOfLE (show A ⊓ B ≤ A from inf_le_left)).op r •
    Coherence.cut M (show A ⊓ B ≤ B from inf_le_right) s,⟨c,b⟩,?_⟩
  filter_upwards [e,d] with y u v
  intro i j
  rw [atGerm_smul,atGerm_cut,germAt_res]
  exact act_rep (u i j.1) (v i j.2)

def sections (J : DefiningIdeal R) (M : Sh R) (U : Opens C) :
    Submodule (Model.Sec J U) (Family J M U) where
  carrier := {f | Regular J M f}
  zero_mem' := regular_zero J M U
  add_mem' := Regular.add
  smul_mem' a _ h := Regular.smul h a

abbrev Vectors (J : DefiningIdeal R) (M : Sh R) (U : Opens C) := ↥(sections J M U)

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
