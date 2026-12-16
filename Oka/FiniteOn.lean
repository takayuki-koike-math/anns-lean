module

public import Oka.AnalyticImage
public import Oka.FiniteTransfer

/-! Finite maps of reduced subspaces. Local holomorphic representatives suffice for the map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.FiniteMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {π : V → B} {Z : Set V} {D : Set B}

open Transfer Second

/-- π represents a holomorphic map on Z. Its values outside Z are arbitrary. -/
structure FiniteOn (π : V → B) (Z : Set V) (D : Set B) : Prop where
  maps : MapsTo π Z D
  proper : IsProperMap (fun z : Z => (⟨π z, maps z.property⟩ : D))
  finite : ∀ p ∈ D, (Points π Z p).Finite
  space : ∀ a ∈ Z, AnalyticSetAt Z a
  hol : ∀ a ∈ Z, ∃ g, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝 a, z ∈ Z → g z = π z

theorem FiniteHolomorphic.onSpace {D : Opens B} (h : FiniteHolomorphic π Z D) : FiniteOn π Z D :=
  ⟨h.maps,h.proper,h.finite,h.space,
    fun a ha => ⟨π,h.hol a ha,Eventually.of_forall fun _ _ => rfl⟩⟩

namespace FiniteOn

variable (h : FiniteOn π Z D)

def map : TopCat.of Z ⟶ TopCat.of D :=
  TopCat.ofHom ⟨fun z => ⟨π z,h.maps z.property⟩,h.proper.continuous⟩

theorem finiteOver : FiniteOver h.map where
  finite p := by
    have hm : MapsTo (Subtype.val : Z → V) (Fiber h.map p) (Points π Z p.val) :=
      fun z hz => ⟨z.property,congrArg Subtype.val (show h.map z = p from hz)⟩
    exact (h.finite p p.property).of_injOn hm Subtype.val_injective.injOn
  closed p U hU := by
    have hc : IsClosed (h.map '' (U : Set Z)ᶜ) := h.proper.isClosedMap _ U.isOpen.isClosed_compl
    refine ⟨⟨_,hc.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨z,hz,he⟩
      exact hz (hU ⟨z,he⟩)
    · intro z hz
      by_contra hn
      exact hz ⟨z,hn,rfl⟩

include h in
theorem model {p : B} (hp : p ∈ D) :
    ∃ g, EqOn g π Z ∧ FiniteAt g Z p := by
  obtain ⟨N,hn,hd⟩ := (h.finite p hp).t2_separation
  choose F ha he using fun a : Points π Z p => h.hol a a.property.1
  let g (z : V) : B := if z ∈ Z then π z else
    if h' : ∃ a : Points π Z p, z ∈ N a then F h'.choose z else 0
  have hg : EqOn g π Z := fun z hz => by simp [g,hz]
  have hm : MapsTo g Z D := fun z hz => (hg hz).symm ▸ (h.maps hz)
  have eq (x) : Points g Z x = Points π Z x := by
    ext z
    exact ⟨fun h' => ⟨h'.1,(hg h'.1).symm.trans h'.2⟩,
      fun h' => ⟨h'.1,(hg h'.1).trans h'.2⟩⟩
  have hh : ∀ a ∈ Points g Z p, AnalyticAt ℂ g a := by
    rw [eq]
    intro z hz
    let a : Points π Z p := ⟨z,hz⟩
    apply (ha a).congr
    filter_upwards [he a,(hn z).2.mem_nhds (hn z).1] with w hw hwN
    by_cases hwz : w ∈ Z
    · exact (hw hwz).trans (hg hwz).symm
    · have hex : ∃ b : Points π Z p, w ∈ N b := ⟨a,hwN⟩
      have e : hex.choose = a := Subtype.ext (hd.elim_set hex.choose.property hz w hex.choose_spec hwN)
      simp only [g,ite_eq_right hwz,dite_eq_left hex,e]
  have hsub : (fun z : Z => (⟨g z,hm z.property⟩ : D)) =
      (fun z : Z => (⟨π z,h.maps z.property⟩ : D)) := funext fun z => Subtype.ext (hg z.property)
  have hproper : IsProperMap (fun z : Z => (⟨g z,hm z.property⟩ : D)) := hsub.symm ▸ h.proper
  refine ⟨g,hg,by rw [eq]; exact h.finite p hp,?_,fun z hz => h.space _ hz.1,hh⟩
  intro F hf
  let l := fun z : Z => (⟨g z,hm z.property⟩ : D)
  let T := (Subtype.val : Z → V) ⁻¹' (interior {z | F z})ᶜ
  have ht : IsClosed (l '' T) := hproper.isClosedMap _ (isOpen_interior.isClosed_compl.preimage
    continuous_subtypeVal)
  have hnot : (⟨p,hp⟩ : D) ∈ (l '' T)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz (mem_interior_iff_mem_nhds.mpr (hf z ⟨z.property,congrArg Subtype.val he⟩))
  obtain ⟨L,ho,he⟩ := isOpen_induced_iff.mp ht.isOpen_compl
  have hpL : p ∈ L := show (⟨p,hp⟩ : D) ∈ (Subtype.val : D → B) ⁻¹' L by rw [he]; exact hnot
  filter_upwards [ho.mem_nhds hpL] with x hx z hz
  have hu : (⟨g z,hm hz.1⟩ : D) ∈ (l '' T)ᶜ := by
    rw [← he]
    change g z ∈ L
    rwa [hz.2]
  have hm : z ∈ interior {z | F z} := by
    by_contra hn
    exact hu ⟨⟨z,hz.1⟩,hn,rfl⟩
  exact interior_subset hm

end FiniteOn

end Oka.FiniteMap
