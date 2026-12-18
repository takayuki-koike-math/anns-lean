module

public import Oka.SubspaceTotal

/-! A presentation by finitely many sections and relations gives a Grauert window with zero outgoing differential. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {J : Type} [Fintype I] [Fintype J] {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

def window (hs : Generates M s) (ht : Relators s i t) : Window M V where
  I := I
  J := Empty
  L := J
  fI := inferInstance
  fJ := inferInstance
  fL := inferInstance
  out := 0
  prev := t
  repr := fun k a _ => total s (k.trans i) a
  onto := by
    intro W j r x hx
    obtain ⟨L,k,hl,a,h⟩ := hs.expand (j.trans i) r x hx
    exact ⟨L,k,hl,a,Subsingleton.elim _ _,h⟩
  cut_repr := by
    intro W L j k a _
    exact ⟨Subsingleton.elim _ _,(total_res _ _).symm⟩
  linear := by
    intro W L K _ j g _ k a
    exact ⟨Subsingleton.elim _ _,total_mix (s := s) (i := j.trans i) (t := g) k a⟩
  exact := fun j a _ => presentation_exact ht j a

def Presented (M : SheafOfModules.{0} S) : Prop :=
  ∀ y : Y, ∃ (U V : Opens Y) (i : V ≤ U), y ∈ V ∧
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (s : I → Sec M U) (t : J → Row S I V),
      Generates M s ∧ Relators s i t

theorem presented (h : Coherent S M) : Presented M := by
  intro y
  obtain ⟨U,hu,I,fI,s,hs⟩ := generating h.1 y
  obtain ⟨V,i,hv,J,fJ,t,ht⟩ := relators h s hu
  exact ⟨U,V,i,hv,I,J,fI,fJ,s,t,hs,ht⟩

theorem Presented.coherent (k : Presented M) (h : Coherent S (SheafOfModules.unit S)) :
    Coherent S M := by
  apply coherent_of_windows h
  intro x
  obtain ⟨U,V,i,hv,I,J,fI,fJ,s,t,hs,ht⟩ := k x
  exact ⟨V,hv,⟨window hs ht⟩⟩
end Oka.Grauert.Restriction
