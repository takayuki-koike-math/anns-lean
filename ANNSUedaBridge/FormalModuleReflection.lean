module

public import ANNSUedaBridge.FormalModuleBound
public import ANNSUedaBridge.FormalModulePredicate

/-! # ANNS IV.2.19. Reflection of regularity for completed monomorphisms -/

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

/-- Agreement of two ordinary representatives at finite order persists
on some neighborhood. -/
theorem near_eq (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (a : x ∈ A) (b : x ∈ B) (s : Coherence.Sec M A) (t : Coherence.Sec M B)
    (e : reduce (J.atPoint x) (At M x) n (atGerm M a s) =
         reduce (J.atPoint x) (At M x) n (atGerm M b t)) :
    ∀ᶠ y in 𝓝 x, ∀ (u : y ∈ A) (v : y ∈ B),
      reduce (J.atPoint y) (At M y) n (atGerm M u s) =
      reduce (J.atPoint y) (At M y) n (atGerm M v t) := by
  let l : A ⊓ B ≤ A := inf_le_left
  let r : A ⊓ B ≤ B := inf_le_right
  let z := Coherence.cut M l s - Coherence.cut M r t
  have d : atGerm M (show x ∈ A ⊓ B from ⟨a,b⟩) z ∈ part (J.atPoint x) (At M x) n := by
    unfold z
    rw [map_sub,atGerm_cut,atGerm_cut]
    exact eq_reduce.mp e
  filter_upwards [Powers.near h hj hm _ z d] with y v
  intro i j
  have w := v ⟨i,j⟩
  unfold z at w
  rw [map_sub,atGerm_cut,atGerm_cut] at w
  exact eq_reduce.mpr w

theorem near_base {p : C} {P : R.space → Prop} (u : ∀ᶠ y in 𝓝 p.val, P y) :
    ∀ᶠ q in 𝓝 p, P q.val :=
  (continuous_subtypeVal.continuousAt : Tendsto _ (𝓝 p) _).eventually u

/-- If the image of a family of completed stalk elements is regular,
the family itself is regular. The bound for an order n is only needed
in a neighborhood of the chosen point. -/
theorem reflect_regular (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
    (hn : Coherent N) (f : M ⟶ N) [Mono f] {z : Family J M U}
    (e : Regular J N (U := U) (fun q => AdicCompletion.map (J.atPoint q.val.val) (atMap f q.val.val) (z q))) :
    Regular J M z := by
  intro p n
  obtain ⟨m,d,l⟩ := bound_near h hj hm hn f p.val.val n
  obtain ⟨A,s,a,t⟩ := e p m
  obtain ⟨x,g⟩ := exists_rep (z p) m
  obtain ⟨B,_,b,u,rfl⟩ := atGerm_exists M a x
  have k := near_eq h hj hn a b s (f.val.app (op B) u) (n := m)
    (by rw [← atGerm_map]; exact (t.self_of_nhds p.property a).symm.trans (map_rep _ g))
  refine ⟨B,u,b,?_⟩
  filter_upwards [t,near_base (p:=p.val) l,near_base (p:=p.val) k,
    near_base (p:=p.val) (show ∀ᶠ y in 𝓝 p.val.val, y ∈ A from A.isOpen.mem_nhds a)]
      with y v q w r
  intro i j
  apply refine_rep d q
  rw [atGerm_map]
  exact (v i r).trans (w r j)

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
