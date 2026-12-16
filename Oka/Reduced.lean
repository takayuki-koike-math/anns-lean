module

public import Oka.NormalGerms

/-! The reduced local ring and its functorial evaluation on analytic representatives. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Third
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Second FiniteMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

open HolGerm
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
variable {Z S T : Set V} {a : V} {π : V → B} {f g : V → ℂ}

def onSubset (Z : Set V) (a : V) : HolGerm V →+* Germ (𝓝[Z] a) ℂ where
  toFun u := u.val.compTendsto (fun x => x-a) ((to_origin a).mono_left nhdsWithin_le_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    rintro ⟨u,f,hf,rfl⟩ ⟨v,g,hg,rfl⟩
    rfl
  map_mul' := by
    rintro ⟨u,f,hf,rfl⟩ ⟨v,g,hg,rfl⟩
    rfl

theorem onSubset_germ (hf : AnalyticAt ℂ f a) :
    onSubset Z a (germAt f a hf) = (f : Germ (𝓝[Z] a) ℂ) := by
  change ((fun x => f (x-a+a)) : Germ (𝓝[Z] a) ℂ) = _
  simp

def ideal (Z : Set V) (a : V) := RingHom.ker (onSubset Z a)
abbrev LocalRing (Z : Set V) (a : V) := HolGerm V ⧸ ideal Z a
abbrev residue (Z : Set V) (a : V) : HolGerm V →+* LocalRing Z a := Ideal.Quotient.mk _

theorem mem_ideal (hf : AnalyticAt ℂ f a) :
    germAt f a hf ∈ ideal Z a ↔ ∀ᶠ z in 𝓝 a, z ∈ Z → f z = 0 := by
  rw [ideal,RingHom.mem_ker,onSubset_germ]
  exact Germ.coe_eq.trans eventually_nhdsWithin_iff

theorem residue_zero (hf : AnalyticAt ℂ f a) :
    residue Z a (germAt f a hf) = 0 ↔ ∀ᶠ z in 𝓝 a, z ∈ Z → f z = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.trans (mem_ideal hf)

theorem residue_eq (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    residue Z a (germAt f a hf) = residue Z a (germAt g a hg) ↔
      ∀ᶠ z in 𝓝 a, z ∈ Z → f z = g z := by
  rw [← sub_eq_zero,← map_sub]
  exact (residue_zero (hf.sub hg)).trans (by simp [sub_eq_zero])

theorem residue_surj (x : LocalRing Z a) :
    ∃ (f : V → ℂ) (hf : AnalyticAt ℂ f a), residue Z a (germAt f a hf) = x := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨f,hf,rfl⟩ := exists_germAt_representative u a
  exact ⟨f,hf,rfl⟩

theorem ideal_anti (h : ∀ᶠ z in 𝓝 a, z ∈ S → z ∈ Z) : ideal Z a ≤ ideal S a := by
  intro u hu
  obtain ⟨f,hf,rfl⟩ := exists_germAt_representative u a
  rw [mem_ideal] at hu ⊢
  filter_upwards [h,hu] with z hz hzu hs using hzu (hz hs)

theorem ideal_eq (h : ∀ᶠ z in 𝓝 a, z ∈ S ↔ z ∈ Z) : ideal S a = ideal Z a :=
  le_antisymm (ideal_anti (h.mono fun _ e => e.mpr)) (ideal_anti (h.mono fun _ e => e.mp))

theorem ideal_sub (hZ : AnalyticSetAt Z a) (h : ideal Z a ≤ ideal S a) :
    ∀ᶠ z in 𝓝 a, z ∈ S → z ∈ Z := by
  obtain ⟨n,F,hF,he⟩ := hZ
  have hi (i) := (mem_ideal (Z := S) (hF i)).mp
    (h ((mem_ideal (hF i)).mpr (he.mono fun _ hz h' => hz.mp h' i)))
  filter_upwards [he,Filter.eventually_all.mpr hi] with z hz hh hs
  exact hz.mpr fun i => hh i hs

theorem analytic_congr (h : AnalyticSetAt Z a) (he : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ S) :
    AnalyticSetAt S a := by
  obtain ⟨n,F,hF,hz⟩ := h
  exact ⟨n,F,hF,(he.and hz).mono fun _ h => h.1.symm.trans h.2⟩

end Oka.Third
