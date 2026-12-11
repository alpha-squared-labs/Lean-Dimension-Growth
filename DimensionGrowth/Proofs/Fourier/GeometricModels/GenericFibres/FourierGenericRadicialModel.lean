/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericRadicialDescent
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothLocus
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericOrdinaryLocality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceModules
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic

/-! A common radicial/open base change for an immersion, its ambient
scheme, the reduced source and its finite coefficients. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem radicial_home {X Y : Scheme.{0}} (u : X ⟶ Y) [UniversalHomeomorphism u] :
    IsHomeomorph u :=
  UniversalHomeomorphism.universally_isHomeomorph (f := u) _ _ _ IsPullback.of_id_snd

private theorem genericFiber_dimension_of_inducing {X X' S S' : Scheme.{0}}
    [IrreducibleSpace S] [IrreducibleSpace S'] (f : X ⟶ S) (p : X' ⟶ S')
    (v : X' ⟶ X) (hv : IsInducing v) (u : S' ⟶ S)
    (hu : u (genericPoint S') = genericPoint S) (fac : v ≫ f = p ≫ u) :
    topologicalKrullDim (p.fiber (genericPoint S')) ≤
      topologicalKrullDim (f.fiber (genericPoint S)) := by
  let a : (p ⁻¹' {genericPoint S'}) → (f ⁻¹' {genericPoint S}) := fun x ↦ ⟨v x.val,by
    change (v ≫ f) x.val = genericPoint S
    rw [fac,Scheme.Hom.comp_apply,show p x.val = genericPoint S' from x.property,hu]⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (p.fiberHomeo _).isHomeomorph,
    IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo _).isHomeomorph]
  exact ((hv.comp IsInducing.subtypeVal).codRestrict (fun x ↦ (a x).property)).topologicalKrullDim_le

variable (k Λ : Type) [Field k] [CommRing Λ] [Finite Λ]
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "A" X:arg => EtaleModules.{0,0} Λ X
local notation "Con" => IsConstructibleEtaleModule Λ

/-- Over affine finite type bases and targets it suffices to handle reduced
sources which are flat and finitely presented over the base and admit a
relative smooth open dense on the generic fibre. All ordinary cohomology
degrees descend to one base open, also for a reducible source. -/
theorem genericOrdinaryImages_of_radicialSmoothTests {n : ℕ}
    (test : ∀ {X' Y' S' : Scheme.{0}} [IsReduced X'] [IsIntegral S'] [IsAffine S'] [IsAffine Y']
      (s' : S' ⟶ Spec (.of k)) [LocallyOfFiniteType s'] [QuasiCompact s']
      (b' : Y' ⟶ S') [LocallyOfFiniteType b'] [QuasiCompact b']
      (j' : X' ⟶ Y') [IsImmersion j'] [QuasiCompact j']
      (F' : A X'), (Con) F' → Flat (j' ≫ b') → FinitePresentation (j' ≫ b') →
      topologicalKrullDim ((j' ≫ b').fiber (genericPoint S')) ≤ n →
      ∀ O : X'.Opens, Smooth (O.ι ≫ (j' ≫ b')) →
        Dense (Subtype.val ⁻¹' (O : Set X') : Set ((j' ≫ b') ⁻¹' {genericPoint S'})) →
        HasGenericOrdinaryImages Λ b' j' F')
    {X Y S : Scheme.{0}} [IsIntegral S] [IsAffine S] [IsAffine Y]
    (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (b : Y ⟶ S) [LocallyOfFiniteType b] [QuasiCompact b]
    (j : X ⟶ Y) [IsImmersion j] [QuasiCompact j] (F : A X) (hc : (Con) F)
    (dim : topologicalKrullDim ((j ≫ b).fiber (genericPoint S)) ≤ n) :
    HasGenericOrdinaryImages Λ b j F := by
  let f := j ≫ b
  have : LocallyOfFiniteType f := MorphismProperty.comp_mem @LocallyOfFiniteType j b
    (IsImmersion.instLocallyOfFiniteType j) ‹LocallyOfFiniteType b›
  have : QuasiCompact f := inferInstanceAs (QuasiCompact (j ≫ b))
  obtain ⟨V,ne,T,θ,fin,home,int,aff,_,_,flat,fp,O,sm,de⟩ :=
    exists_radicial_reduction_dense_smooth_open f
  let U := b ⁻¹ᵁ V
  let W := j ⁻¹ᵁ U
  let q := b ∣_ V
  let i := j ∣_ U
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian s
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian S := ⟨⟩
  have : Nonempty V.toScheme := ne.to_subtype
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian U.toScheme := ⟨⟩
  have : QuasiCompact V.ι := quasiCompact_of_noetherianSpace_source V.ι
  let Q := pullback θ q
  let P := pullback (θ ≫ V.ι) f
  let pp := pullback.fst (θ ≫ V.ι) f
  let px := pullback.snd (θ ≫ V.ι) f
  let b' := pullback.fst θ q
  let u := pullback.snd θ q
  have outer : IsPullback pp px (θ ≫ V.ι) f := IsPullback.of_hasPullback _ _
  let openPB : IsPullback (i ≫ q) W.ι V.ι f :=
    (isPullback_morphismRestrict j U).paste_horiz (isPullback_morphismRestrict b V)
  let v₀ := openPB.lift (pp ≫ θ) px (by rw [Category.assoc,outer.w])
  have inner : IsPullback pp v₀ θ (i ≫ q) := IsPullback.of_bot' outer openPB
  let ambient : IsPullback b' u θ q := IsPullback.of_hasPullback _ _
  let j₀ := ambient.lift pp (v₀ ≫ i) (by rw [Category.assoc,inner.w])
  have left : IsPullback j₀ v₀ u i := IsPullback.of_right' inner ambient
  let r := P.nilradical.subschemeι
  let j' := r ≫ j₀
  let v := r ≫ v₀
  let F₀ := (I W.ι).obj F
  let F' := (I v).obj F₀
  have : IsAffineHom q := inferInstanceAs (IsAffineHom (b ∣_ V))
  have : IsAffine Q := isAffine_of_isAffineHom b'
  have : IsReduced P.nilradical.subscheme := isReduced_nilradical_subscheme P
  have : IsImmersion j₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback left.flip
    (inferInstance : IsImmersion i)
  have : QuasiCompact j₀ := MorphismProperty.IsStableUnderBaseChange.of_isPullback left.flip
    (inferInstance : QuasiCompact i)
  have : IsImmersion j' := inferInstanceAs (IsImmersion (r ≫ j₀))
  have : QuasiCompact j' := inferInstanceAs (QuasiCompact (r ≫ j₀))
  have : UniversalHomeomorphism u := Stacks.Etale.universalHomeomorphism_of_isPullback ambient.flip
  have : UniversalHomeomorphism v₀ := Stacks.Etale.universalHomeomorphism_of_isPullback inner.flip
  have : UniversalHomeomorphism v := universalHomeomorphism_comp _ _
    (universalHomeomorphism_nilradical_subschemeι P) ‹UniversalHomeomorphism v₀›
  have w : v ≫ i = j' ≫ u := by simp only [v,j',Category.assoc,left.w]
  have base : u ≫ q = b' ≫ θ := ambient.w.symm
  apply hasGenericOrdinaryImages_of_baseOpen Λ b j F V
  apply hasGenericOrdinaryImages_of_radicial Λ i j' q b' u v θ (radicial_home θ) w base F₀
  have eq : j' ≫ b' = r ≫ pp := by simp only [j',Category.assoc,j₀,IsPullback.lift_fst]
  have gen : θ (genericPoint T) = genericPoint V.toScheme := by
    apply IsGenericPoint.eq _ (genericPoint_spec _)
    simpa only [Set.image_univ,(radicial_home θ).surjective.range_eq,closure_univ] using
      (genericPoint_spec T).image θ.continuous
  have comm : (v ≫ W.ι) ≫ f = (j' ≫ b') ≫ (θ ≫ V.ι) := by
    rw [eq]
    simp only [v,Category.assoc,v₀,IsPullback.lift_snd_assoc,←outer.w]
  have dim' := (genericFiber_dimension_of_inducing f (j' ≫ b') (v ≫ W.ι)
    (W.ι.isOpenEmbedding.isInducing.comp (radicial_home v).isEmbedding.isInducing)
    (θ ≫ V.ι) (by rw [Scheme.Hom.comp_apply,gen,genericPoint_eq_of_isOpenImmersion]) comm).trans dim
  refine test (θ ≫ V.ι ≫ s) b' j' F' ?_ ?_ ?_ dim' O ?_ ?_
  · exact isConstructibleEtaleModule_etaleModuleInverseImage Λ v F₀
      (isConstructibleEtaleModule_etaleModuleInverseImage Λ W.ι F hc)
  · rw [eq]; exact flat
  · rw [eq]; exact fp
  · rw [eq]; exact sm
  · rw [eq]; exact de

end DimensionGrowth.Fourier
