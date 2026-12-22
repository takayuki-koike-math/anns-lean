module

public import ANNSUedaBridge.GlobalCoefficients
public import ANNSUedaBridge.GlobalTraceGluing
public import ANNSUedaBridge.AmbientLocal

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Every global section along a compact center is represented by a single holomorphic function -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections
local notation "J" => 𝓘(ℂ,ℂ × ℂ)

def ofOpen {D : Opens X} (h : C ⊆ D) (f : X → ℂ)
    (hf : ContMDiffOn J 𝓘(ℂ) ∞ f D) : Along C :=
  ⟨fun p => Main.scalarPointGerm D D.isOpen f hf p.val.val (h p.val.property),
    fun p => ⟨D,D.isOpen,h p.val.property,f,hf,fun _ _ => rfl⟩⟩

theorem local_section (x : Along C) (p : C) :
    ∃ (U : Opens X) (_ : p.val ∈ U) (f : X → ℂ) (hf : ContMDiffOn J 𝓘(ℂ) ∞ f U),
      ∀ q : C,∀ h : q.val ∈ U,
        atPoint q x = Main.scalarPointGerm U U.isOpen f hf q.val h := by
  obtain ⟨U,ho,hp,f,hf,e⟩ :=
    (show Regular Subtype.val x.val from x.property) ⟨p,trivial⟩
  exact ⟨⟨U,ho⟩,hp,f,hf,fun q => e ⟨q,trivial⟩⟩

theorem realize [T2Space X] (hc : IsCompact C) (x : Along C) :
    ∃ (D : Opens X) (h : C ⊆ D) (g : X → ℂ) (hg : ContMDiffOn J 𝓘(ℂ) ∞ g D),
      ofOpen h g hg = x := by
  choose U u f hf e using local_section x
  have p (i j y : C) (hi : y.val ∈ U i) (hj : y.val ∈ U j) :
      f i =ᶠ[𝓝 y.val] f j := same_raw ((e i y hi).symm.trans (e j y hj))
  obtain ⟨D,h,g,d⟩ := glue hc U u f p
  have hg : ContMDiffOn J 𝓘(ℂ) ∞ g D := by
    intro y hy
    obtain ⟨i,a,b⟩ := d y hy
    exact (((hf i).contMDiffAt ((U i).isOpen.mem_nhds a)).congr_of_eventuallyEq b).contMDiffWithinAt
  refine ⟨D,h,g,hg,GlobalSections.ext fun y => ?_⟩
  obtain ⟨i,a,b⟩ := d y (h y.property)
  refine Eq.trans ?_ (e i y a).symm
  exact eq_raw (D:=D) (ho:=D.isOpen) (hf:=hg) (hd:=h y.property) b

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
