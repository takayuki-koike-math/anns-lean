module

public import Oka.GlobalInterpolation
public import Oka.SteinGeneratorChange

/-! Oka–Cartan A for Stein spaces. A single finite list of global sections suffices
on a neighbourhood of a given compact subset, even with no global dimension bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {M : SheafOfModules.{0} A.R} {E : Tower A}


/-- A section over the whole space as a compatible family over all opens. -/
def asGlobal (s : Transfer.Sec M ⊤) : M.sections :=
  PresheafOfModules.sectionsMk (fun U => rst M (le_top (a := U.unop)) s)
    (by intro U W i; exact rst_rst M i.unop.le le_top _)

def GeneratesOn (M : SheafOfModules.{0} A.R) (U : Opens X) {J : Type} [Fintype J]
    (g : J → Transfer.Sec M ⊤) : Prop :=
  ∀ {W : Opens X}, W ≤ U → ∀ (s : Transfer.Sec M W) (p : X), p ∈ W →
    ∃ T : Opens X, ∃ k : T ≤ W, p ∈ T ∧ ∃ b : J → Coeff A.R T,
      (∑ j, b j • rst M le_top (g j)) = rst M k s


theorem point_theoremA [T2Space X] (E : Tower A) (H : IsStein A)
    (h : Coherent A.R M) (p : X) :
    ∃ (J : Type) (_ : Fintype J) (g : J → Sec M ⊤) (U : Opens X),
      p ∈ U ∧ GeneratesOn M U g := by
  obtain ⟨k,hk⟩ := E.cover p
  let D := E.tail k
  have hp : p ∈ D.L 0 := hk
  obtain ⟨F⟩ := frames D H h
  obtain ⟨g,m,he,hm⟩ := F.interpolate_generators H h hp
  have hgen : Spans M (F.gen 0) := Spans.restrict (F.span 0) (Frame.shrink D 0)
  obtain ⟨V,i,hv,hg⟩ := (D.P 0).changed H ((D.P 0).inner_le hp) hp
    (f := fun j => rst M le_top (g j)) hgen m he hm
  refine ⟨F.J 0,inferInstance,g,V,hv,?_⟩
  intro W j s x hx
  obtain ⟨T,l,ht,b,hb⟩ := hg j s x hx
  exact ⟨T,l,ht,b,by simpa only [rst_rst] using hb⟩

variable [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]

theorem IsStein.compact_theoremA (H : IsStein A) (h : Coherent A.R M)
    {C : Set X} (hc : IsCompact C) :
    ∃ (J : Type) (_ : Fintype J) (g : J → Sec M ⊤) (U : Opens X),
      C ⊆ U ∧ GeneratesOn M U g := by
  obtain ⟨E⟩ := H.tower
  choose J fj g W hw hg using point_theoremA E H h
  obtain ⟨S,hS⟩ := hc.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  let : ∀ p : S, Fintype (J p.val) := fun _ => fj _
  let I := Σ p : S, J p.val
  let G : I → Sec M ⊤ := fun u => g u.1.val u.2
  let U : Opens X := ⟨⋃ p : S, (W p.val : Set X),isOpen_iUnion (fun _ => (W _).isOpen)⟩
  refine ⟨I,inferInstance,G,U,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,hw'⟩ := mem_iUnion₂.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,hw'⟩
  · intro V i s x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (i hx)
    let j : V ⊓ W p.val ≤ V := inf_le_left
    obtain ⟨T,k,ht,b,hb⟩ := hg p.val inf_le_right (rst M j s) x ⟨hx,hp⟩
    rw [rst_rst] at hb
    refine ⟨T,k.trans j,ht,?_⟩
    apply (Submodule.mem_span_range_iff_exists_fun (Coeff A.R T)
      (v := fun u => rst M le_top (G u))).mp
    rw [← hb]
    exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨p,a⟩,rfl⟩))

omit [LocallyCompactSpace X] [SigmaCompactSpace X] in
theorem Tower.theoremA (E : Tower A) (H : IsStein A) (h : Coherent A.R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  apply SiteSections.freeHom_epi_of_covering_span
  intro W s p hp
  obtain ⟨J,fj,g,U,hu,hg⟩ := point_theoremA E H h p
  let i : W ⊓ U ≤ W := inf_le_left
  obtain ⟨T,k,ht,b,hb⟩ := hg inf_le_right (rst M i s) p ⟨hp,hu⟩
  rw [rst_rst] at hb
  refine ⟨T,homOfLE (k.trans i),?_,ht⟩
  change rst M (k.trans i) s ∈ Submodule.span (Coeff A.R T)
    (show Set (Transfer.Sec M T) from Set.range (fun z : M.sections => z.val (op T)))
  rw [← hb]
  exact Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨asGlobal (g j),rfl⟩))


theorem IsStein.theoremA (H : IsStein A) (h : Coherent A.R M) :
    Epi (M.freeHomEquiv.symm (id : M.sections → M.sections)) := by
  obtain ⟨E⟩ := H.tower
  exact E.theoremA H h

end Oka.Stein
