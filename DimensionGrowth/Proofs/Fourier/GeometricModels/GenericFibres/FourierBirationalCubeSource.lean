/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteCubeTop
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactSupportCurves.DenseOpenDimension
import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-! Top cohomology under proper birational maps whose source has finite coordinates over the target. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

theorem fourierBirationalAtGeneric (f : X ⟶ Y) [IsDominant f]
    (h : IsIso (f.stalkMap (genericPoint X))) : IsBirational f := by
  rw [isBirational_iff]
  simpa only [genericPoints_eq_singleton,Set.bijOn_singleton,Set.mem_singleton_iff,forall_eq] using
    And.intro (f.genericPoint_eq_of_isDominant) h

/-- Both dominant factors of a birational map of integral schemes are birational. -/
theorem fourierBirational_factors (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g]
    (b : IsBirational (f ≫ g)) : IsBirational f ∧ IsBirational g := by
  let x := genericPoint X
  have eq : f x = genericPoint Y := f.genericPoint_eq_of_isDominant
  have cart := b.isIso_stalkMap x (by simp [x,genericPoints_eq_singleton])
  rw [Scheme.Hom.stalkMap_comp] at cart
  let l := f.stalkMap x
  let r := g.stalkMap (f x)
  have : IsIso (r ≫ l) := cart
  have inj : Function.Injective l := by
    have hF : IsField (Y.presheaf.stalk (f x)) := by rw [eq]; exact Field.toIsField Y.functionField
    let := hF.toField
    exact l.hom.injective
  have bij := (ConcreteCategory.isIso_iff_bijective (r ≫ l)).mp cart
  have : IsIso l := (ConcreteCategory.isIso_iff_bijective l).mpr ⟨inj,fun z ↦ by
    obtain ⟨c,hc⟩ := bij.surjective z
    exact ⟨r c,hc⟩⟩
  have ir : IsIso r := IsIso.of_isIso_comp_right r l
  refine ⟨fourierBirationalAtGeneric f this,fourierBirationalAtGeneric g ?_⟩
  rw [← eq]
  exact ir

/-- A proper birational source has dimension at most that of its proper target. -/
theorem fourierBirational_sourceDimension_le {K : Type} [Field K] (p : Y ⟶ Spec (.of K)) [IsProper p]
    (f : X ⟶ Y) [IsProper f] (bir : IsBirational f) : topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have : Finite (irreducibleComponents X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have : Finite (irreducibleComponents Y) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  have := bir.isDominant
  obtain ⟨U,dense,iso⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f bir
    (Or.inl inferInstance) (Or.inl ⟨inferInstance,inferInstance⟩)
  have : Nonempty U := dense.nonempty.to_subtype
  have : Nonempty (f ⁻¹ᵁ U) := Nonempty.map (inv (f ∣_ U)) inferInstance
  let i := (f ⁻¹ᵁ U).ι
  have d : DenseRange i := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact (topologicalKrullDim_le_of_isOpenImmersion_of_denseRange K (f ≫ p) i d).trans
    ((Scheme.homeoOfIso (asIso (f ∣_ U))).isHomeomorph.topologicalKrullDim_eq.trans_le U.isOpenEmbedding.isInducing.topologicalKrullDim_le)

/-- The relative product of the parameter scheme with the glued coordinate lines,
presented as successive one-coordinate projections. -/
@[expose] def fourierRelativeLineTower {K : Type} [Field K] {A : Scheme.{0}} (p : A ⟶ Spec (.of K)) : ℕ → Over A
  | 0 => Over.mk (𝟙 A)
  | n+1 => let T := fourierRelativeLineTower p n
           Over.mk (pullback.fst (T.hom ≫ p) (projectiveLine K ↘ Spec (.of K)) ≫ T.hom)

variable {K : Type} [Field K]
local notation "b" => (projectiveLine K ↘ Spec (.of K))

theorem fourierRelativeLineTower_proper {A : Scheme.{0}} (p : A ⟶ Spec (.of K)) (n : ℕ) :
    IsProper (fourierRelativeLineTower p n).hom := by
  have : IsProper (b) := projectiveLine_isProper_inst K
  induction n with
  | zero => exact inferInstanceAs (IsProper (𝟙 A))
  | succ n ih => exact inferInstanceAs (IsProper (pullback.fst ((fourierRelativeLineTower p n).hom ≫ p) (b) ≫ _))

/-- A finite morphism into the relative product with n lines, birational over the original base, preserves top cohomology. -/
theorem fourierRelativeLineTower_birationalTop [IsAlgClosed K] [NeZero (2 : K)]
    {A : Scheme.{0}} [IsIntegral A] (p : A ⟶ Spec (.of K)) [IsProper p] (n d : ℕ)
    (dim : topologicalKrullDim A ≤ (d+1 : ℕ)) :
    ∀ (B : Scheme.{0}) [IsIntegral B] (h : B ⟶ (fourierRelativeLineTower p n).left) [IsFinite h],
      IsBirational (h ≫ (fourierRelativeLineTower p n).hom) →
      Nonempty (fourierOrdinaryConstantBinary A (2*(d+1)) ≃+ fourierOrdinaryConstantBinary B (2*(d+1))) := by
  have : IsProper (b) := projectiveLine_isProper_inst K
  induction n with
  | zero =>
    intro B _ h fin bir
    let k : B ⟶ A := h
    have : IsFinite k := fin
    have bk : IsBirational (k ≫ 𝟙 A) := bir
    rw [Category.comp_id] at bk
    exact fourierFiniteBirational_top p k bk d dim
  | succ n ih =>
    intro B _ h _ bir
    let P := fourierRelativeLineTower p n
    have : IsProper P.hom := fourierRelativeLineTower_proper p n
    let s := P.hom ≫ p
    let r := h ≫ pullback.fst s (b)
    have : IsProper r := inferInstanceAs (IsProper (h ≫ pullback.fst s (b)))
    let ν := r.toImage
    let c := r.imageι
    let g := c ≫ P.hom
    have : IsIntegral r.image := inferInstance
    have : IsProper (ν ≫ c) := by rw [show ν ≫ c = r from r.toImage_imageι]; infer_instance
    have : IsProper ν := IsProper.of_comp ν c
    have : IsProper g := inferInstanceAs (IsProper (c ≫ P.hom))
    have fac : ν ≫ g = h ≫ (fourierRelativeLineTower p (n+1)).hom := by
      change r.toImage ≫ r.imageι ≫ P.hom = h ≫ pullback.fst s (b) ≫ P.hom
      rw [← Category.assoc,Scheme.Hom.toImage_imageι]; exact Category.assoc _ _ _
    have birational : IsBirational (ν ≫ g) := fac.symm ▸ bir
    have := birational.isDominant
    have : IsDominant g := IsDominant.of_comp ν g
    obtain ⟨bv,bg⟩ := fourierBirational_factors ν g birational
    obtain ⟨base⟩ := ih r.image c bg
    let O := (projectiveLineXChart K).opensRange
    let V := (projectiveLineYChart K).opensRange
    have : IsAffine O.toScheme := isAffineOpen_opensRange _
    have : IsAffine V.toScheme := isAffineOpen_opensRange _
    let pre (T : (projectiveLine K).Opens) := h ⁻¹ᵁ ((pullback.snd s (b)) ⁻¹ᵁ T)
    have aff (T : (projectiveLine K).Opens) [IsAffine T.toScheme] : IsAffineHom ((pre T).ι ≫ ν) := by
      have : IsAffineHom (((pre T).ι ≫ ν) ≫ c) := by
        rw [Category.assoc,show ν ≫ c = r from r.toImage_imageι]
        exact fourierGraph_relativeAffineChart s (b) h T
      exact IsAffineHom.of_comp ((pre T).ι ≫ ν) c
    have := aff O
    have := aff V
    have cov : pre O ⊔ pre V = ⊤ := by
      change (h ≫ pullback.snd s (b)) ⁻¹ᵁ (O ⊔ V) = ⊤
      rw [show O ⊔ V = ⊤ from fourierRelativeLine_chartCover K]; rfl
    obtain ⟨next⟩ := fourierTwoChartBirational_top (g ≫ p) ν bv _ _ cov d
      ((fourierBirational_sourceDimension_le p g bg).trans dim)
    exact ⟨base.trans next⟩

/-- The relative tower is the base change of the product of coordinate lines. -/
theorem fourierRelativeLineTower_cartesian {A : Scheme.{0}} (p : A ⟶ Spec (.of K)) (n : ℕ) :
    ∃ h : (fourierRelativeLineTower p n).left ⟶ (fourierGluedCube K n).Xbar,
      IsPullback h (fourierRelativeLineTower p n).hom (fourierGluedCube K n).p p := by
  induction n with
  | zero =>
    let q := (fourierGluedCube K 0).p
    have : IsIso q := inferInstanceAs (IsIso (𝔸(Fin 0; Spec (.of K)) ↘ Spec (.of K)))
    refine ⟨p ≫ inv q,?_⟩
    change IsPullback (p ≫ inv q) (𝟙 A) q p
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  | succ n ih =>
    obtain ⟨j,H⟩ := ih
    let f := (fourierRelativeLineTower p n).hom
    let q := (fourierGluedCube K n).p
    let m := pullback.lift (pullback.fst (f ≫ p) (b) ≫ j) (pullback.snd (f ≫ p) (b)) (by
      rw [Category.assoc,show j ≫ q = f ≫ p from H.w,pullback.condition] : _ ≫ q = _ ≫ (b))
    have sq : IsPullback m (pullback.fst (f ≫ p) (b)) (pullback.fst q (b)) j := by
      apply IsPullback.of_right _ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback q (b)).flip
      rw [show m ≫ _ = _ from pullback.lift_snd _ _ _,show j ≫ q = f ≫ p from H.w]
      exact (IsPullback.of_hasPullback (f ≫ p) (b)).flip
    exact ⟨m,sq.paste_vert H⟩

/-- An integral proper birational source finite over any product of projective lines
has the same ordinary binary top group as the target. The number of lines is unrestricted. -/
theorem fourierBirational_top_of_finiteCubeSource [IsAlgClosed K] [NeZero (2 : K)] {A B : Scheme.{0}}
    [IsIntegral A] [IsIntegral B] (p : A ⟶ Spec (.of K)) [IsProper p] (f : B ⟶ A) (bir : IsBirational f)
    (n : ℕ) (h : B ⟶ (fourierGluedCube K n).Xbar) [IsFinite h] (eq : h ≫ (fourierGluedCube K n).p = f ≫ p)
    (d : ℕ) (dim : topologicalKrullDim A ≤ (d+1 : ℕ)) :
    Nonempty (fourierOrdinaryConstantBinary A (2*(d+1)) ≃+ fourierOrdinaryConstantBinary B (2*(d+1))) := by
  obtain ⟨j,H⟩ := fourierRelativeLineTower_cartesian p n
  let m := H.lift h f eq
  have : IsSeparated j := MorphismProperty.of_isPullback H.flip (inferInstanceAs (IsSeparated p))
  have : IsFinite (m ≫ j) := by rw [show m ≫ j = h from H.lift_fst _ _ _]; infer_instance
  have : IsFinite m := IsFinite.of_comp m j
  exact fourierRelativeLineTower_birationalTop p n d dim B m (by rw [show m ≫ _ = f from H.lift_snd _ _ _]; exact bir)

end DimensionGrowth
