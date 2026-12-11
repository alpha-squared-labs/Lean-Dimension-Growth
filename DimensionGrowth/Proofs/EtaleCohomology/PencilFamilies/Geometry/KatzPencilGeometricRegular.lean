/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilFieldMember
import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral

/-! The codimension-two argument of Katz, Lemma 9, on the actual
base-changed ambient scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Ample
open Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Nonvanishing in the one-dimensional fibre of an invertible module is
preserved when a section vanishing at the point is subtracted. -/
private theorem sub_nonvanishing_at {V : Scheme.{0}} (D : V.Modules)
    (h w : Γ(D, ⊤)) (r : Γ(V, ⊤)) (x : V)
    (hh : x ∈ nonvanishingLocus D h) (hw : x ∉ nonvanishingLocus D w) :
    x ∈ nonvanishingLocus D (h - r • w) := by
  have hv : x ∉ nonvanishingLocus D (r • w) := fun hx ↦ hw (nonvanishingLocus_smul_subset D r w hx)
  rw [mem_nonvanishingLocus_iff] at hh hv ⊢
  push Not at hv
  rw [map_sub]
  intro hz
  exact hh (by simpa using (Stacks.ModuleStalk.maximalSmul D x).add_mem hz hv)

private theorem pullbackNonvanishing_twice {V W X : Scheme.{0}} (g : V ⟶ W) (p : W ⟶ X)
    (D : X.Modules) (s : Γ(D, ⊤)) (x : V) :
    x ∈ nonvanishingLocus _ (pullbackGlobalSections g _ (pullbackGlobalSections p D s)) ↔
      p (g x) ∈ nonvanishingLocus D s := by
  rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections,
    ← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  rfl

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap k Ω))
local notation "Y" => (pullback f (u) : Scheme)
local notation "a" => pullback.fst f (u)
local notation "b" => pullback.snd f (u)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
variable (A : X.Modules) [IsInvertibleModule X A] (m : ℕ)
    (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))

/-- Transport the nonvanishing test through the isomorphism used to define
the member in its degree-d bundle. -/
private theorem pencilPullbackSection_mem {V W : Scheme.{0}} (g : V ⟶ W) (E : W.Modules)
    (F : V.Modules) (e : (Scheme.Modules.pullback g).obj E ≅ F) (σ : Γ(E, ⊤)) (s : F.sections)
    (hs : s = pencilPullbackSection g E F e σ) (x : V)
    (hx : x ∈ nonvanishingLocus _ (pullbackGlobalSections g E σ)) :
    x ∈ nonvanishingLocus F (s.eval (op ⊤)) := by
  subst s
  have ev : (pencilPullbackSection g E F e σ).eval (op ⊤) =
      e.hom.app ⊤ (pullbackGlobalSections g E σ) :=
    (Stacks.NonvanishingSpelling.sectionsEquiv V F).apply_symm_apply _
  rwa [ev, nonvanishingLocus_congr]

private theorem graphSection_nonvanishing (D : X.Modules) (h v : Γ(D, ⊤)) (t : Ω) (x : (Y))
    (hh : (a) x ∈ nonvanishingLocus D h) (hv : (a) x ∉ nonvanishingLocus D v) :
    x ∈ nonvanishingLocus _ (pullbackGlobalSections (pencilFieldGraph f t) _
      (pencilProductSection f D h v)) := by
  let p := pullback.fst f (π)
  let g := pencilFieldGraph f t
  have comp : p (g x) = (a) x :=
    congrArg (fun m : (Y) ⟶ X ↦ m x) (show g ≫ p = (a) from pullback.lift_fst ..)
  rw [pencilFieldSection_at]
  apply sub_nonvanishing_at
  · exact (pullbackNonvanishing_twice g p D h x).mpr (comp ▸ hh)
  · exact fun hx ↦ hv (comp ▸ (pullbackNonvanishing_twice g p D v x).mp hx)

/-- A geometric point of Z(L) at which H is nonzero belongs to the
nonvanishing locus of the actual field member. -/
private theorem pencilFieldMember_nonvanishing (t : Ω) (x : (Y))
    (hL : (a) x ∉ nonvanishingLocus _ (globalSection X _ L))
    (hH : (a) x ∈ nonvanishingLocus _ H) :
    x ∈ nonvanishingLocus _ ((pencilFieldMember f A m L G H t).eval (op ⊤)) := by
  let D := natTensorPow A (1 + m)
  let g := pencilFieldGraph f t
  let E := (Scheme.Modules.pullback (pullback.fst f (π))).obj D
  let B := (Scheme.Modules.pullback (a)).obj A
  let F := natTensorPow B (1 + m)
  let v := globalSection X D (mul L G)
  let σ := pencilProductSection f D H v
  let e := pencilFieldEquationIso f A (1 + m) t
  have hv : (a) x ∉ nonvanishingLocus D v :=
    fun h ↦ hL ((Set.ext_iff.mp (nonvanishingLocus_mul A 1 m L G) ((a) x)).mp h).1
  exact pencilPullbackSection_mem g E F e σ (pencilFieldMember f A m L G H t) rfl x
    (graphSection_nonvanishing f D H v t x hH hv)

/-- The geometric hypotheses of Lemma 9 imply regularity at every parameter in
the chosen field. Both dimension tests take place over that same extension. -/
theorem pencilFieldMember_regular_of_codimension_two (hf : IsProjectiveMorphism f) (amp : IsAmple X A)
    (geom : IsIntegral (Y) ∨ (AlgebraicGeometry.IsCohenMacaulay (Y) ∧
      ∀ C ∈ irreducibleComponents (Y), topologicalKrullDim C = topologicalKrullDim (Y)))
    (pos : 0 < topologicalKrullDim (Y))
    (base : topologicalKrullDim ((a).base ⁻¹' ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩
      (nonvanishingLocus _ H)ᶜ) : Set (Y)) + 1 < topologicalKrullDim (Y)) (t : Ω) :
    AlgebraicGeometry.IsRegularSection (Y).sheaf.obj (Y).ringCatSheaf.property
      (pencilFieldMember f A m L G H t) := by
  have := isProper_of_isProjectiveMorphism (b) (hf.baseChange (u))
  have := LocallyOfFiniteType.isLocallyNoetherian (b)
  have : CompactSpace (Y) := QuasiCompact.compactSpace_of_compactSpace (b)
  have : IsNoetherian (Y) := ⟨⟩
  have : IsAffineHom (a) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom (u))
  let A₁ := natTensorPow A 1
  have : IsInvertibleModule X A₁ := isInvertibleModule_natTensorPow A 1
  let e : A₁ ≅ A := eqToIso (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) A 1) ≪≫ tensorPowModuleOneIso X A
  let B := (Scheme.Modules.pullback (a)).obj A₁
  let s := pullbackGlobalSections (a) A₁ (globalSection X _ L)
  have ample := sectionPolarization_ample (a) A₁ ((Stacks.RelativeVeryAmple.isAmple_congr A₁ A e).mpr amp)
  let Z := (nonvanishingLocus B s)ᶜ
  have zeroSet : Z = (a).base ⁻¹' (nonvanishingLocus _ (globalSection X _ L))ᶜ :=
    congrArg (fun U : Set (Y) ↦ Uᶜ)
      (Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections (a) A₁ _).symm
  let F := natTensorPow ((Scheme.Modules.pullback (a)).obj A) (1 + m)
  let σ := pencilFieldMember f A m L G H t
  have inv : AlgebraicGeometry.SheafOfModules.IsInvertible (Y).sheaf.obj (Y).ringCatSheaf.property F := isInvertibleModule_natTensorPow _ _
  have witness (C : Set (Y)) (hC : topologicalKrullDim (Y) ≤ topologicalKrullDim (C ∩ Z : Set (Y)) + 1) :
      ∃ x ∈ C, x ∈ nonvanishingLocus F (σ.eval (op ⊤)) := by
    have hn : ¬ C ∩ Z ⊆ (a).base ⁻¹' ((nonvanishingLocus _ (globalSection X _ L))ᶜ ∩ (nonvanishingLocus _ H)ᶜ) :=
      fun h ↦ (base.trans_le hC).not_ge (add_le_add_left (topologicalKrullDim_le_of_subset h) 1)
    obtain ⟨x, hx, ho⟩ := Set.not_subset.mp hn
    have hL : (a) x ∉ nonvanishingLocus _ (globalSection X _ L) := by
      have hz := hx.2
      rwa [zeroSet] at hz
    exact ⟨x, hx.1, pencilFieldMember_nonvanishing f A m L G H t x hL (by_contra fun h ↦ ho ⟨hL,h⟩)⟩
  rcases geom with hI | ⟨cm, equidim⟩
  · obtain ⟨x, _, hx⟩ := witness Set.univ (by
      rw [Set.univ_inter]
      exact section_dim_le_one_add (b) B s (ample_section_has_zero (b) pos B ample s))
    apply AlgebraicGeometry.isRegularSection_of_eval_top_ne_zero F
    intro hz
    change x ∈ nonvanishingLocus F (σ.eval (op ⊤)) at hx
    rw [show σ.eval (op ⊤) = 0 from hz, mem_nonvanishingLocus_iff, map_zero] at hx
    exact hx (Submodule.zero_mem _)
  · apply cmScheme_section_regular cm F
    apply (show Dense (genericPoints (Y)) from dense_iff_closure_eq.mpr genericPoints.closure).mono
    intro y hy
    let C := closure ({y} : Set (Y))
    have hc : C ∈ irreducibleComponents (Y) := hy
    have hd := equidim C hc
    obtain ⟨x, hx, hσ⟩ := witness C (by
      rw [← hd]
      exact component_dim_le_section_add_one (b) B ample s C hc (hd.trans_gt pos))
    exact (specializes_iff_mem_closure.mpr hx).mem_open
      (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus (Y) F _) hσ

end DimensionGrowth.Katz
