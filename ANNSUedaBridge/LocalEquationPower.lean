module

public import ANNSUedaBridge.PanelGerms

/-! # ANNS IV.2.27. Dividing by powers of a reduced equation on a fixed patch. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X]
    {C : Set X} {U V : Opens X} {x : X} {m n : ℕ}

open Functions
namespace Division
variable {J : Type} {Ω : Set X} (A : Cover C J Ω) (i : J) (hU : (U : Set X) ⊆ A.domain i)

theorem cancel {R : Type} [CommRing R] {g : R} (h : Injective fun a : R => a * g)
    (n : ℕ) : Injective fun a : R => g^n * a := by
  induction n with
  | zero => intro a b he; simpa using he
  | succ n ih =>
    intro a b he
    change g^(n+1) * a = g^(n+1) * b at he
    rw [pow_succ,mul_right_comm,mul_right_comm (g^n) g b] at he
    exact ih (h he)

include hU in
theorem local_division (f : X → ℂ) (hf : ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ f U)
    (hd : ∀ x ∈ C,∀ (hx : x ∈ U),
      Main.scalarPointGerm U U.isOpen f hf x hx ∈ ideal C x ^ n) (p : U) :
    ∃ (W : Opens X), p.val ∈ W ∧ W ≤ U ∧ ∃ (b : X → ℂ),
      ContMDiffOn 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ b W ∧ ∀ y ∈ W,f y = (A.coord i y)^n * b y := by
  let hw := (A.holomorphic i).mono hU
  by_cases h : p.val ∈ C
  · have e : Ideal.span {Main.scalarPointGerm U U.isOpen (A.coord i) hw p.val p.property} =
        ideal C p.val := A.generates i _ ⟨h,hU p.property⟩
    obtain ⟨W,b,ho,hp,hs,hb,he⟩ := exists_local_factor_of_center_power C U U.isOpen
      (A.coord i) f hw hf p.val p.property e n (hd p h p.property)
    exact ⟨⟨W,ho⟩,hp,hs,b,hb,fun _ h => he h⟩
  let W := (U : Set X) ∩ (A.coord i) ⁻¹' {0}ᶜ
  have ho : IsOpen W :=
    hw.continuousOn.isOpen_inter_preimage U.isOpen isClosed_singleton.isOpen_compl
  have hp : p.val ∈ W := ⟨p.property,fun e => h ((A.zero_iff i _ (hU p.property)).mp e)⟩
  have hn (y) (hy : y ∈ W) : A.coord i y ≠ 0 := hy.2
  refine ⟨⟨W,ho⟩,hp,inter_subset_left,fun y => ((A.coord i y)^n)⁻¹ * f y,?_,?_⟩
  · exact (((hw.mono inter_subset_left).pow n).inv₀
      (fun y hy => pow_ne_zero n (hn y hy))).mul (hf.mono inter_subset_left)
  intro y hy
  exact (mul_inv_cancel_left₀ (pow_ne_zero n (hn y hy)) (f y)).symm

end Division

end
end ANNS.ChapterIV.JetTopology
