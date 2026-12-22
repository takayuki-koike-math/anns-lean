module

public import ANNSUedaBridge.TraceLift
public import ANNSUedaBridge.OrderLeading

/-! # ANNS IV.6.9. Holomorphic ambient germs along a subspace. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open Topology
open ANNS.ChapterIV.GermCohomology
namespace AnalyticGerm
variable {Y : Type} [TopologicalSpace Y] {ι : Y → X} {U V : Opens Y}

/-- Local representability as germs of a single ambient holomorphic function. -/
def Regular (ι : Y → X) {U : Opens Y} (a : ∀ p : U,Stalk (ι p.val)) : Prop :=
  ∀ p : U, ∃ (W : Set X) (ho : IsOpen W), ι p.val ∈ W ∧
    ∃ (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W),
      ∀ (q : U) (hq : ι q.val ∈ W), a q = Main.scalarPointGerm W ho f hf (ι q.val) hq

variable {a b : ∀ p : U,Stalk (ι p.val)}

theorem Regular.locality (hi : IsInducing ι)
    (h : ∀ p : U,∃ (V : Opens Y) (_ : p.val ∈ V) (j : V ≤ U),
      Regular ι (U := V) (fun q => a ⟨q.val,j q.property⟩)) : Regular ι a := by
  intro p
  obtain ⟨V,hp,j,hj⟩ := h p
  obtain ⟨D,hd,he⟩ := hi.isOpen_iff.mp V.isOpen
  obtain ⟨W,ho,hp',f,hf,hh⟩ := hj ⟨p.val,hp⟩
  have hi' : ι p.val ∈ D := show p.val ∈ ι ⁻¹' D from he.symm ▸ hp
  refine ⟨D ∩ W,hd.inter ho,⟨hi',hp'⟩,f,hf.mono inter_subset_right,?_⟩
  intro q hq
  have hq' : q.val ∈ V := show q.val ∈ (V : Set Y) from he ▸ (show q.val ∈ ι ⁻¹' D from hq.1)
  exact hh ⟨q.val,hq'⟩ hq.2

theorem Regular.res (h : Regular ι a) (j : V ≤ U) :
    Regular ι (U := V) (fun q => a ⟨q.val,j q.property⟩) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,he⟩ := h ⟨p.val,j p.property⟩
  exact ⟨D,ho,hp,f,hf,fun q => he ⟨q.val,j q.property⟩⟩

theorem Regular.add (ha : Regular ι a) (hb : Regular ι b) : Regular ι (a+b) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,he⟩ := ha p
  obtain ⟨W,hw,hp',g,hg,he'⟩ := hb p
  refine ⟨D ∩ W,ho.inter hw,⟨hp,hp'⟩,f+g,
    (hf.mono inter_subset_left).add (hg.mono inter_subset_right),?_⟩
  intro q hq
  exact congrArg₂ (· + ·) (he q hq.1) (he' q hq.2)

theorem Regular.mul (ha : Regular ι a) (hb : Regular ι b) : Regular ι (a*b) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,he⟩ := ha p
  obtain ⟨W,hw,hp',g,hg,he'⟩ := hb p
  refine ⟨D ∩ W,ho.inter hw,⟨hp,hp'⟩,f*g,
    (hf.mono inter_subset_left).mul (hg.mono inter_subset_right),?_⟩
  intro q hq
  exact congrArg₂ (· * ·) (he q hq.1) (he' q hq.2)

theorem Regular.neg (ha : Regular ι a) : Regular ι (-a) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,he⟩ := ha p
  exact ⟨D,ho,hp,-f,hf.neg,fun q hq => congrArg Neg.neg (he q hq)⟩

def functions (hi : IsInducing ι) : Coeff (fun p => Stalk (ι p)) where
  pred a := Regular ι a
  res i _ ha := ha.res i.le
  locality _ h := Regular.locality hi fun p => by
    obtain ⟨D,hp,j,hj⟩ := h p
    exact ⟨D,hp,j.le,hj⟩
  zero_mem _ _ := ⟨univ,isOpen_univ,trivial,fun _ => 0,contMDiffOn_const,fun _ _ => rfl⟩
  add_mem := Regular.add
  neg_mem := Regular.neg

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
