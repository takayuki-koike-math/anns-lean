module

public import Oka.FiniteFibres

/-! The analytic image theorem for proper holomorphic maps with finite fibres. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second Metric HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

variable {π : V → B} {Z : Set V} {p : B}

theorem image_union {S T : Set B} (hS : AnalyticSetAt S p) (hT : AnalyticSetAt T p) :
    AnalyticSetAt (S ∪ T) p := by
  obtain ⟨n,f,hf,he⟩ := hS
  obtain ⟨m,g,hg,hg'⟩ := hT
  let e := Fintype.equivFin (Fin n × Fin m)
  refine ⟨_, fun i z => f (e.symm i).1 z * g (e.symm i).2 z, fun _ => (hf _).mul (hg _), ?_⟩
  filter_upwards [he,hg'] with x hx hxx
  rw [Set.mem_union,hx,hxx]
  constructor
  · rintro (h|h) i <;> simp [h]
  · intro h
    by_cases h' : ∀ i, f i x = 0
    · exact Or.inl h'
    obtain ⟨i,hi⟩ := not_forall.mp h'
    exact Or.inr (fun j => by simpa [hi] using h (e (i,j)))

theorem FiniteAt.image [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (h : FiniteAt π Z p) :
    AnalyticSetAt (π '' Z) p := by
  let : Fintype (Points π Z p) := h.finite.fintype
  obtain ⟨S⟩ := h.separation
  have hu (s : Finset (Points π Z p)) :
      AnalyticSetAt {x | ∃ a ∈ s, x ∈ π '' (Z ∩ S.U a)} p := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1,fun _ _ => 1,fun _ => analyticAt_const,by simp⟩
    | @insert a s _ ih =>
      have h' := image_union (local_image (S.small a) a.property.2 (S.analytic a)
        (h.hol _ a.property)) ih
      convert h' using 1
      ext x
      simp
  obtain ⟨n,f,hf,he⟩ := hu Finset.univ
  refine ⟨n,f,hf,?_⟩
  filter_upwards [he,S.cover] with x hx hc
  rw [← hx]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨a,ha⟩ := hc z ⟨hz,rfl⟩
    exact ⟨a,Finset.mem_univ _,z,⟨hz,ha⟩,rfl⟩
  · rintro ⟨a,_,z,⟨hz,_⟩,rfl⟩
    exact ⟨z,hz,rfl⟩

open TopologicalSpace

/-- A proper map to the open set D is defined on the reduced analytic subset Z.
The ambient function π is used only on Z and in the local holomorphy requirement. -/
structure FiniteHolomorphic (π : V → B) (Z : Set V) (D : Opens B) : Prop where
  maps : MapsTo π Z D
  proper : IsProperMap (fun z : Z => (⟨π z, maps z.property⟩ : D))
  finite : ∀ p ∈ D, (Points π Z p).Finite
  space : ∀ a ∈ Z, AnalyticSetAt Z a
  hol : ∀ a ∈ Z, AnalyticAt ℂ π a

theorem FiniteHolomorphic.atPoint {D : Opens B} (h : FiniteHolomorphic π Z D)
    (hp : p ∈ D) : FiniteAt π Z p := by
  refine ⟨h.finite _ hp, ?_, fun z hz => h.space z hz.1, fun z hz => h.hol z hz.1⟩
  intro F hf
  let g := fun z : Z => (⟨π z,h.maps z.property⟩ : D)
  let T := (Subtype.val : Z → V) ⁻¹' (interior {z | F z})ᶜ
  have ht : IsClosed (g '' T) := h.proper.isClosedMap _ (isOpen_interior.isClosed_compl.preimage
    continuous_subtypeVal)
  have hnot : (⟨p,hp⟩ : D) ∈ (g '' T)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz (mem_interior_iff_mem_nhds.mpr (hf z ⟨z.property,congrArg Subtype.val he⟩))
  have ho := D.isOpen.isOpenMap_subtypeVal _ ht.isOpen_compl
  filter_upwards [ho.mem_nhds ⟨⟨p,hp⟩,hnot,rfl⟩] with x hx z hz
  obtain ⟨u,hu,rfl⟩ := hx
  have hm : z ∈ interior {z | F z} := by
    by_contra hn
    exact hu ⟨⟨z,hz.1⟩,hn,Subtype.ext hz.2⟩
  exact interior_subset hm

end Oka.FiniteMap
