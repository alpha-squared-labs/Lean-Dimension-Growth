/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzIntrinsicPencil
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSectionRing
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeData
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.CartesianSquare
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! The total pencil of Katz, Lemma 9, for sections of a line bundle on X. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Ample Stacks.GradedSections Stacks.TensorPowers Stacks.SectionProduct
attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
local notation "P" => Spec (CommRingCat.of (Polynomial k))
local notation "p" => Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k))
local notation "pr₁" => pullback.fst f (p)
local notation "pr₂" => pullback.snd f (p)

/-- The universal section H − T·LG on the product over k with the parameter line. -/
def pencilProductSection (D : X.Modules) (H LG : Γ(D, ⊤)) :
    Γ((Scheme.Modules.pullback (pr₁)).obj D, ⊤) :=
  pullbackGlobalSections (pr₁) D H -
    (pr₂).appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom Polynomial.X) •
      pullbackGlobalSections (pr₁) D LG

variable (A : X.Modules) [IsInvertibleModule X A] (m : ℕ)
    (L : powSections A 1) (G : powSections A m) (H : Γ(natTensorPow A (1 + m), ⊤))

/-- The ideal of the zero scheme in X ×ₖ 𝔸¹, for arbitrary intrinsic sections. -/
def intrinsicTotalIdeal : (pullback f (p)).IdealSheafData := by
  let D := natTensorPow A (1 + m)
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D :=
    isInvertibleModule_natTensorPow A (1 + m)
  exact AlgebraicGeometry.zeroScheme (pullback f (p)) ((Scheme.Modules.pullback (pr₁)).obj D)
    (pencilProductSection f D H (globalSection X D (mul L G)))

/-- The actual total pencil projects to the parameter line. -/
def intrinsicTotalProjection : (intrinsicTotalIdeal f A m L G H).subscheme ⟶ (P) :=
  (intrinsicTotalIdeal f A m L G H).subschemeι ≫ (pr₂)

/-- A closed subscheme of the base change of the proper ambient scheme is proper over 𝔸¹. -/
theorem intrinsicTotalProjection_proper [IsProper f] : IsProper (intrinsicTotalProjection f A m L G H) := by
  unfold intrinsicTotalProjection
  infer_instance

/-- If the ambient scheme embeds in a projective space over k, the total pencil embeds
in the corresponding relative projective space over the parameter line. -/
theorem intrinsicTotalProjection_projective (hf : IsProjectiveMorphism f) :
    IsProjectiveMorphism (intrinsicTotalProjection f A m L G H) := by
  obtain ⟨n, i, hi, h⟩ := hf.baseChange (p)
  exact ⟨n, (intrinsicTotalIdeal f A m L G H).subschemeι ≫ i, inferInstance, by
    rw [Category.assoc, h]; rfl⟩

/-- The rational point of the parameter line with coordinate t. -/
def pencilParameter (t : k) : Spec (.of k) ⟶ (P) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

@[simp] theorem pencilParameter_over (t : k) : pencilParameter t ≫ (p) = 𝟙 _ := by
  rw [pencilParameter, ← Spec.map_comp]
  simpa using congrArg Spec.map (show CommRingCat.ofHom Polynomial.C ≫
    CommRingCat.ofHom (Polynomial.evalRingHom t) = 𝟙 (CommRingCat.of k) by ext; simp)

/-- The inclusion of X at the parameter t in the product with the parameter line. -/
def pencilParameterGraph (t : k) : X ⟶ pullback f (p) :=
  pullback.lift (𝟙 X) (f ≫ pencilParameter t) (by simp)

theorem pencilParameterGraph_cartesian (t : k) :
    IsPullback (pencilParameterGraph f t) f (pr₂) (pencilParameter t) := by
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback f (p))
  simpa [pencilParameterGraph] using (IsPullback.of_id_fst (f := f))

/-- Pulling the zero scheme back to a parameter gives the scheme of zeros of the
pulled-back universal section, with its full scheme structure. -/
theorem pencilProduct_fibre_cartesian (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (H LG : Γ(D, ⊤)) (t : k) :
    let j := pencilParameterGraph f t
    let E := (Scheme.Modules.pullback (pr₁)).obj D
    let s := pencilProductSection f D H LG
    let Z := AlgebraicGeometry.zeroScheme (pullback f (p)) E s
    let Zt := AlgebraicGeometry.zeroScheme X ((Scheme.Modules.pullback j).obj E) (pullbackGlobalSections j E s)
    IsPullback (Stacks.Divisors.zeroSchemePullbackMap j E s) (Zt.subschemeι ≫ f)
      (Z.subschemeι ≫ (pr₂)) (pencilParameter t) :=
  (Stacks.Divisors.isPullback_zeroSchemePullbackMap (pencilParameterGraph f t)
    ((Scheme.Modules.pullback (pr₁)).obj D) (pencilProductSection f D H LG)).flip.paste_vert
      (pencilParameterGraph_cartesian f t)

/-- The coordinate T restricts along the graph to the constant scalar t. -/
theorem pencilParameterGraph_coordinate (t : k) :
    (pencilParameterGraph f t).appTop.hom
      ((pr₂).appTop.hom ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom Polynomial.X)) =
    f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t) := by
  let a := CommRingCat.ofHom (Polynomial.evalRingHom t)
  have h := congrArg (fun m : CommRingCat.of (Polynomial k) ⟶ Γ(X, ⊤) ↦ m.hom Polynomial.X)
    (show (Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ (pr₂).appTop ≫ (pencilParameterGraph f t).appTop =
      a ≫ (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop by
      rw [← Scheme.Hom.comp_appTop, show pencilParameterGraph f t ≫ (pr₂) = f ≫ pencilParameter t
        from pullback.lift_snd .., Scheme.Hom.comp_appTop, ← Category.assoc,
        show (pencilParameter t) = Spec.map a from rfl, ← Scheme.ΓSpecIso_inv_naturality a, Category.assoc])
  change _ = f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((Polynomial.evalRingHom t) Polynomial.X)) at h
  simpa using h

/-- Evaluation of a pencil equation commutes with pullback of its sections and scalar. -/
theorem pullbackGlobalSections_sub_smul {X Y : Scheme.{0}} (g : X ⟶ Y) (D : Y.Modules) (a b : Γ(D, ⊤)) (r : Γ(Y, ⊤)) :
    pullbackGlobalSections g D (a - r • b) =
      pullbackGlobalSections g D a - g.appTop.hom r • pullbackGlobalSections g D b := by
  rw [pullbackGlobalSections_eq_unit]
  let m := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app D).val.app (op ⊤)
  change m.hom (a - r • b) = m.hom a - r • m.hom b
  exact (m.hom.map_sub a (r • b)).trans (congrArg (fun z ↦ m.hom a - z) (m.hom.map_smul r b))

/-- Specializing the universal coefficient T reduces the pencil equation to H − t·LG
after pulling the two sides to the same line bundle. -/
theorem pencilProductSection_at (D : X.Modules) (H LG : Γ(D, ⊤)) (t : k) :
    let j := pencilParameterGraph f t
    let E := (Scheme.Modules.pullback (pr₁)).obj D
    let r := f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t)
    pullbackGlobalSections j E (pencilProductSection f D H LG) =
      pullbackGlobalSections j E (pullbackGlobalSections (pr₁) D (H - r • LG)) := by
  let j := pencilParameterGraph f t
  have scalar (r : Γ(X, ⊤)) : j.appTop.hom ((pr₁).appTop.hom r) = r := by
    change ((pr₁).appTop ≫ j.appTop).hom r = r
    rw [← Scheme.Hom.comp_appTop, show j ≫ (pr₁) = 𝟙 X from pullback.lift_fst ..]
    rfl
  dsimp only
  rw [pencilProductSection, pullbackGlobalSections_sub_smul, pullbackGlobalSections_sub_smul (pr₁),
    pullbackGlobalSections_sub_smul, pencilParameterGraph_coordinate, scalar]

/-- The inverse image of the ideal of the total pencil under the graph at t is exactly
the ideal of Katz's intrinsic member. This compares the full scheme structures. -/
theorem intrinsicTotalIdeal_at (t : k) :
    (intrinsicTotalIdeal f A m L G H).comap (pencilParameterGraph f t) =
      @AlgebraicGeometry.zeroScheme X (natTensorPow A (1 + m)) (isInvertibleModule_natTensorPow A (1 + m))
        ((intrinsicPencilMember A m L G H (f.appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom t))).eval (op ⊤)) := by
  let D := natTensorPow A (1 + m)
  have hD : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D :=
    isInvertibleModule_natTensorPow A (1 + m)
  let LG := globalSection X D (mul L G)
  change (AlgebraicGeometry.zeroScheme _ ((Scheme.Modules.pullback (pr₁)).obj D)
    (pencilProductSection f D H LG)).comap _ = _
  rw [← Stacks.Divisors.zeroScheme_pullback, pencilProductSection_at, Stacks.Divisors.zeroScheme_pullback,
    Stacks.Divisors.zeroScheme_pullback, ← Scheme.IdealSheafData.comap_comp,
    show pencilParameterGraph f t ≫ (pr₁) = 𝟙 X from pullback.lift_fst ..,
    Scheme.IdealSheafData.comap_id, intrinsicPencilMember_eval]

section Extension
variable {K : Type} [Field K] [Algebra k K]
local notation "gₖ" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "aₖ" => pullback.fst f (gₖ)
local notation "bₖ" => pullback.snd f (gₖ)

/-- Evaluation of the parameter at a point with values in an extension field. -/
def pencilFieldParameter (t : K) : Spec (.of K) ⟶ (P) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k K) t))

@[simp] theorem pencilFieldParameter_over (t : K) : pencilFieldParameter (k := k) t ≫ (p) = (gₖ) := by
  rw [pencilFieldParameter, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (Polynomial.eval₂RingHom_comp_C _ _))

/-- The graph from the base-changed ambient scheme to the total product. -/
def pencilFieldGraph (t : K) : pullback f (gₖ) ⟶ pullback f (p) :=
  pullback.lift (aₖ) ((bₖ) ≫ pencilFieldParameter t) (by simp [pullback.condition])

theorem pencilFieldGraph_cartesian (t : K) :
    IsPullback (pencilFieldGraph f t) (bₖ) (pr₂) (pencilFieldParameter t) := by
  apply IsPullback.of_right _ (pullback.lift_snd ..) (IsPullback.of_hasPullback f (p))
  simpa [pencilFieldGraph] using (IsPullback.of_hasPullback f (gₖ))

/-- At any field-valued point, including the generic point, the scheme-theoretic
fibre is the zero scheme of the pulled-back pencil section. -/
theorem pencilField_fibre_cartesian (D : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property D]
    (H LG : Γ(D, ⊤)) (t : K) :
    let j := pencilFieldGraph f t
    let E := (Scheme.Modules.pullback (pr₁)).obj D
    let s := pencilProductSection f D H LG
    let Z := AlgebraicGeometry.zeroScheme (pullback f (p)) E s
    let Zt := AlgebraicGeometry.zeroScheme (pullback f (gₖ)) ((Scheme.Modules.pullback j).obj E)
      (pullbackGlobalSections j E s)
    IsPullback (Stacks.Divisors.zeroSchemePullbackMap j E s) (Zt.subschemeι ≫ (bₖ))
      (Z.subschemeι ≫ (pr₂)) (pencilFieldParameter t) :=
  (Stacks.Divisors.isPullback_zeroSchemePullbackMap (pencilFieldGraph f t)
    ((Scheme.Modules.pullback (pr₁)).obj D) (pencilProductSection f D H LG)).flip.paste_vert
      (pencilFieldGraph_cartesian f t)

/-- The equation on that fibre is the difference of the two pulled-back sections
with coefficient the chosen element of the extension field. -/
theorem pencilFieldSection_at (D : X.Modules) (H LG : Γ(D, ⊤)) (t : K) :
    let j := pencilFieldGraph f t
    let E := (Scheme.Modules.pullback (pr₁)).obj D
    let r := (bₖ).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom t)
    pullbackGlobalSections j E (pencilProductSection f D H LG) =
      pullbackGlobalSections j E (pullbackGlobalSections (pr₁) D H) -
        r • pullbackGlobalSections j E (pullbackGlobalSections (pr₁) D LG) := by
  let e := CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k K) t)
  have h := congrArg (fun m : CommRingCat.of (Polynomial k) ⟶ Γ(pullback f (gₖ), ⊤) ↦ m.hom Polynomial.X)
    (show (Scheme.ΓSpecIso (.of (Polynomial k))).inv ≫ (pr₂).appTop ≫ (pencilFieldGraph f t).appTop =
      e ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ (bₖ).appTop by
      rw [← Scheme.Hom.comp_appTop, show pencilFieldGraph f t ≫ (pr₂) = (bₖ) ≫ pencilFieldParameter t
        from pullback.lift_snd .., Scheme.Hom.comp_appTop, ← Category.assoc,
        show pencilFieldParameter (k := k) t = Spec.map e from rfl, ← Scheme.ΓSpecIso_inv_naturality e, Category.assoc])
  dsimp only
  rw [pencilProductSection, pullbackGlobalSections_sub_smul]
  change (pencilFieldGraph f t).appTop.hom ((pr₂).appTop.hom
    ((Scheme.ΓSpecIso (.of (Polynomial k))).inv.hom Polynomial.X)) =
    (bₖ).appTop.hom ((Scheme.ΓSpecIso (.of K)).inv.hom (Polynomial.eval₂ _ t Polynomial.X)) at h
  rw [Polynomial.eval₂_X] at h
  rw [h]
end Extension

section
attribute [local instance] Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

/-- The incidence scheme maps affinely to the original ambient scheme. -/
theorem intrinsicTotal_ambient_affine : IsAffineHom ((intrinsicTotalIdeal f A m L G H).subschemeι ≫ (pr₁)) := by
  have : IsAffineHom (pr₁) :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom (p))
  infer_instance

/-- Katz's intrinsic incidence scheme itself has this section-ring model over the
original parameter line. The polarization is the pullback of the ambient ample bundle. -/
theorem intrinsicTotal_flat_iff_sectionRingProj_flat {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (A : X.Modules) [IsInvertibleModule X A] (m : ℕ)
    (L : powSections A 1) (G : powSections A m)
    (H : Γ(natTensorPow A (1 + m), ⊤))
    (M : X.Modules) [IsInvertibleModule X M] (amp : IsAmple X M) :
    let I := intrinsicTotalIdeal f A m L G H
    let i := I.subschemeι ≫ pullback.fst f (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
    let B := (Scheme.Modules.pullback i).obj M
    let q := intrinsicTotalProjection f A m L G H
    Flat q ↔ Flat (Proj.toSpecZero (Stacks.AmpleFiniteAvoidance.grading B) ≫ Spec.map (CommRingCat.ofHom (sectionRingCoefficient q B))) := by
  dsimp only
  let i := (intrinsicTotalIdeal f A m L G H).subschemeι ≫
    pullback.fst f (Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)))
  have : IsAffineHom i := intrinsicTotal_ambient_affine f A m L G H
  have := intrinsicTotalProjection_proper f A m L G H
  apply flat_iff_sectionRingProj_flat
  exact sectionPolarization_ample i M amp

/-- For the actual Katz pencil, it suffices to compare the dimensions of the
global sections tensored to each closed point with those at the generic point,
in sufficiently high degrees depending on the point. -/
theorem intrinsicTotal_flat_of_sectionFibreRank (hf : IsProjectiveMorphism f)
    (M : X.Modules) [IsInvertibleModule X M] (amp : IsAmple X M) :
    let i := (intrinsicTotalIdeal f A m L G H).subschemeι ≫ (pr₁)
    let B := (Scheme.Modules.pullback i).obj M
    let q := intrinsicTotalProjection f A m L G H
    (∀ (v : Ideal (Polynomial k)) [v.IsPrime], v ≠ ⊥ → ∃ N : ℕ, ∀ j ≥ N,
      sectionFibreRank q B j v = sectionFibreRank q B j ⊥) → Flat q := by
  dsimp only
  let i := (intrinsicTotalIdeal f A m L G H).subschemeι ≫ (pr₁)
  have : IsAffineHom i := intrinsicTotal_ambient_affine f A m L G H
  exact projective_flat_of_sectionFibreRank _ _ (intrinsicTotalProjection_projective f A m L G H hf)
    (sectionPolarization_ample i M amp)

end

end DimensionGrowth.Katz
