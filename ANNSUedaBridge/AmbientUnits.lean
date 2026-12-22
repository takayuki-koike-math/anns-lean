module

public import ANNSUedaBridge.AmbientFunctions

/-! # ANNS IV.6.9. Invertibility and nonvanishing representatives. -/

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


abbrev Star (x : X) := Additive (Stalk x)ˣ

def eval (x : X) : Stalk x →+* ℂ := Line.GlobalJet.value (⟨x,trivial⟩ : (univ : Set X))

omit [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] in
theorem eval_ne (x : X) (u : Star x) : eval x (u.toMul : Stalk x) ≠ 0 :=
  isUnit_iff_ne_zero.mp (u.toMul.isUnit.map (eval x))

variable {a b : ∀ p : U,Star (ι p.val)}

def Invertible (ι : Y → X) {U : Opens Y} (a : ∀ p : U,Star (ι p.val)) :=
  Regular ι (fun q => (a q).toMul.val)

theorem Invertible.near (h : Invertible ι a) (p : U) :
    ∃ (W : Set X) (ho : IsOpen W), ι p.val ∈ W ∧
      ∃ (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f W)
        (hne : ∀ x ∈ W, f x ≠ 0),
        ∀ (q : U) (hq : ι q.val ∈ W),
          (a q).toMul = Line.unitGerm W ho f hf hne (ι q.val) hq := by
  obtain ⟨D,ho,hp,f,hf,he⟩ := h p
  have hw := hf.continuousOn.isOpen_inter_preimage ho (isOpen_ne_fun continuous_id
    (continuous_const (y := (0:ℂ))))
  have hn := eval_ne _ (a p)
  have hne : f (ι p.val) ≠ 0 := fun e => hn ((congrArg (eval _) (he p hp)).trans e)
  exact ⟨_,hw,⟨hp,hne⟩,f,hf.mono inter_subset_left,fun _ hx => hx.2,
    fun q hq => Units.ext (he q hq.1)⟩

theorem Invertible.neg (h : Invertible ι a) : Invertible ι (-a) := by
  intro p
  obtain ⟨D,ho,hp,f,hf,hn,he⟩ := h.near p
  refine ⟨D,ho,hp,fun x => (f x)⁻¹,hf.inv₀ hn,fun q hq => ?_⟩
  exact congrArg (fun u : (Stalk (ι q.val))ˣ => (u⁻¹).val) (he q hq)

def units (hi : IsInducing ι) : Coeff (fun p => Star (ι p)) where
  pred a := Invertible ι a
  res i _ ha := Regular.res ha i.le
  locality _ h := Regular.locality hi fun p => by
    obtain ⟨D,hp,j,hj⟩ := h p
    exact ⟨D,hp,j.le,hj⟩
  zero_mem _ _ := ⟨univ,isOpen_univ,trivial,fun _ => 1,contMDiffOn_const,fun _ _ => rfl⟩
  add_mem ha hb := Regular.mul ha hb
  neg_mem := Invertible.neg

abbrev ambient (X : Type) [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] := units (IsInducing.id (X := X))

abbrev along (C : Set X) := units (IsInducing.subtypeVal (t := C))

end AnalyticGerm

end
end ANNS.ChapterIV.SmoothCurve
