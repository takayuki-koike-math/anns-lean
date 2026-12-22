import ANNSUedaBridge.LittleO

open Set Filter ANNS.ChapterIV.SmoothCurve ANNS.ChapterV
open scoped Topology Manifold ContDiff Asymptotics

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X} {m : ℕ}
    (hs : Smooth Z) (hc : IsCompact Z) (hk : IsConnected Z) (hf : FiniteType Z m)

include hs hc hk hf

-- A single function with two-sided estimates for every transverse equation.
example {a : ℝ} (ha : (m:ℝ) < a) :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧ Transverse Z a φ := by
  obtain ⟨V,φ,ho,hz,h,_,ht⟩ := theorem_4_6_factor hs hc hk hf ha
  exact ⟨V,φ,ho,hz,h,ht⟩

-- The factor multiplying the inverse power is smooth across Z and one on Z.
example :
    ∃ (V : Set X) (φ : X → ℝ),IsOpen V ∧ Z ⊆ V ∧ Strong (V \ Z) φ ∧
      ∀ p : Z,∃ (D : Equation Z p) (b : X → ℝ),∀ᶠ x in 𝓝 p.val,
        SmoothAt b x ∧ 0 < b x ∧ (x ∈ Z → b x = 1) ∧
        (x ∉ Z → φ x = ‖D.func x‖ ^ (-(2 * (m : ℝ))) * b x) :=
  theorem_4_6_normalized hs hc hk hf

example {b : ℝ} {u r : X → ℝ} (hr : Radius Z r) (hb : 0 < b) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : u =o[punctured Z] (fun x => r x ^ (-b))) :
    ∃ (V : Set X) (M : ℝ),IsOpen V ∧ Z ⊆ V ∧ ∀ x ∈ V \ Z,u x = M :=
  theorem_4_6_little_o hs hc hk hf hr hb hl hu hg

example {b : ℝ} {u : X → ℝ} (hb : 0 < b) (hl : b < (m:ℝ))
    (hu : PshGerm Z u) (hg : LocalBelow Z b u) (p : Z) :
    ∃ M : ℝ,∀ᶠ x in 𝓝[Zᶜ] p.val,u x = M := by
  obtain ⟨V,M,ho,hz,h⟩ := theorem_4_6_local hs hc hk hf hb hl hu hg
  refine ⟨M,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hz p.property)),
    self_mem_nhdsWithin] with x hx hx' using h x ⟨hx,hx'⟩

#print axioms ANNS.ChapterV.PshOn.transfer
#print axioms ANNS.ChapterV.PshOn.real_germ
#print axioms ANNS.ChapterV.theorem_4_6_little_o
#print axioms ANNS.ChapterV.theorem_4_6_extended
