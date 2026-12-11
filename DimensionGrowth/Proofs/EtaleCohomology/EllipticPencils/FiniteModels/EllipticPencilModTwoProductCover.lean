/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverHomGermDetection

/-! The mod-two twisted dual is a retract of the permutation module on
the product of the actual degree-three cover and the additive torsor.
Only constant-coefficient top classes on that product enter detection. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} (R : Type) [CommRing R] (V Z : S.Etale) [IsFinite V.hom]
local notation "P" X:arg => coverPermutationSheaf R X
local notation "H" => linearHomSheaf (P V) (P Z)
variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (p : Spec (.of Ω) ⟶ S)
local notation "Φ" => Scheme.pointSmallEtale p
local notation "F" => (Φ).sheafFiber (A := ModuleCat.{0} R)
local notation "V₀" => (Φ).fiber.obj V
local notation "Z₀" => (Φ).fiber.obj Z
local notation "I₀" => (Φ).fiber.obj (V ⨯ Z)

def coverColumnMap : (F).obj H →ₗ[R] (V₀ → (Z₀ →₀ R)) where
  toFun x v := (permutationFibre R Φ Z).hom (fibreHomMap (P V) (P Z) Φ x (coverBasisGerm R Φ V v))
  map_add' x y := by funext i; simp
  map_smul' t x := by funext i; simp

omit [IsFinite V.hom] in
theorem coverColumn_injective (inj : Function.Injective (fibreHomMap (P V) (P Z) Φ)) :
    Function.Injective (coverColumnMap R V Z p) := by
  intro a b h
  apply inj
  let e := permutationFibre R Φ V
  apply (cancel_epi e.inv).mp
  apply ModuleCat.free_hom_ext
  intro i
  have basis : e.inv (ModuleCat.freeMk i) = coverBasisGerm R Φ V i := by
    apply e.toLinearEquiv.injective
    exact (e.toLinearEquiv.apply_symm_apply _).trans (permutationFibre_basis R Φ i).symm
  change fibreHomMap (P V) (P Z) Φ a (e.inv (ModuleCat.freeMk i)) = fibreHomMap (P V) (P Z) Φ b (e.inv (ModuleCat.freeMk i))
  rw [basis]
  exact (permutationFibre R Φ Z).toLinearEquiv.injective (congrFun h i)

theorem coverMatrixMap_isIso_at [Finite V₀]
    (inj : Function.Injective (fibreHomMap (P V) (P Z) Φ)) :
    IsIso ((F).map (coverMatrixMap R V Z)) := by
  let e := permutationFibre R Φ (V ⨯ Z)
  let f := (F).map (coverMatrixMap R V Z)
  let c := coverColumnMap R V Z p
  let points := coverPointProduct Φ V Z
  let curry : (I₀ →₀ R) ≃ₗ[R] (V₀ → (Z₀ →₀ R)) :=
    (Finsupp.domLCongr points).trans ((Finsupp.curryLinearEquiv R).trans (Finsupp.linearEquivFunOnFinite ..))
  have eq : c.comp (f.hom.comp e.inv.hom) = curry.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    funext v
    have gen : e.inv (ModuleCat.freeMk t) = coverBasisGerm R Φ (V ⨯ Z) t := by
      apply e.toLinearEquiv.injective
      exact (e.toLinearEquiv.apply_symm_apply _).trans (permutationFibre_basis R Φ t).symm
    change (permutationFibre R Φ Z).hom (fibreHomMap (P V) (P Z) Φ (f (e.inv (ModuleCat.freeMk t))) _) = curry (Finsupp.single t 1) v
    rw [gen,coverMatrixMap_entry]
    change _ = ((Finsupp.domLCongr points (Finsupp.single t (1:R))).curry) v
    rw [Finsupp.domLCongr_single,Finsupp.curry_single,show points t = _ from coverPointProduct_apply Φ V Z t]
    split_ifs with h
    · subst v
      rw [Finsupp.single_eq_same]
      exact permutationFibre_basis R Φ _
    · rw [Finsupp.single_eq_of_ne h, map_zero]
  have onto : Function.Surjective (c.comp (f.hom.comp e.inv.hom)) := eq ▸ curry.surjective
  have one : Function.Injective (c.comp (f.hom.comp e.inv.hom)) := eq ▸ curry.injective
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y xy
    have cmp := one (a₁ := e.hom x) (a₂ := e.hom y)
    apply e.toLinearEquiv.injective
    apply cmp
    change c (f (e.inv (e.hom x))) = c (f (e.inv (e.hom y)))
    rw [Iso.hom_inv_id_apply,Iso.hom_inv_id_apply,xy]
  · intro x
    obtain ⟨a,ha⟩ := onto (c x)
    exact ⟨e.inv a,coverColumn_injective R V Z p inj ha⟩

/-- Over a single étale cover enumerating the sheets of V, the
global product-cover map is an isomorphism. Z can be nonsplit. -/
def coverMatrixIso_of_sheets {T : S.Etale} {I : Type} [Finite I]
    (surj : Function.Surjective T.hom) (sheet : I → (T ⟶ V))
    (enum : ∀ (x : S) (y : (Scheme.pointSmallEtale (geometricPoint x)).fiber.obj T),
      Function.Surjective (fun i ↦ (Scheme.pointSmallEtale (geometricPoint x)).fiber.map (sheet i) y)) :
    P (V ⨯ Z) ≅ H := by
  have : IsIso (coverMatrixMap R V Z) := by
    apply (((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).jointlyReflectIsomorphisms
      (ModuleCat.{0} R)).isIso_iff _).mpr
    rintro ⟨_,⟨x⟩⟩
    let Ψ := Scheme.pointSmallEtale (geometricPoint x)
    obtain ⟨t,ht⟩ := surj x
    obtain ⟨y,_⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective (geometricPoint x) (geometricPoint_image x) T ⟨t,ht⟩
    let : Finite ((Scheme.pointSmallEtale (geometricPoint x)).fiber.obj V) := Finite.of_surjective _ (enum x y)
    exact coverMatrixMap_isIso_at R V Z (geometricPoint x) (coverHomFibre_injective (P Z) Ψ y sheet enum)
  exact asIso (coverMatrixMap R V Z)

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients AffineEtaleStalk
set_option quotPrecheck false
variable {K : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
variable (k : Type) [Field k] [Fintype k] [Algebra k K]
local notation "V" => primitiveTwoCover m d e
local notation "Z" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "Λ" => Level k 1
local notation "A" => FixedSquareEllipticOpen.Ring m d e
local notation "W" => equation m d e
local notation "layer" => EllipticHalving.tower (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
  (halfScalar_spec m d e) (normalizedElliptic m d e) 0

abbrev modTwoProductCover := V ⨯ Z

instance modTwoProductCover_finite : IsFinite (modTwoProductCover m d e k).hom := by
  obtain ⟨basis⟩ := (finiteEtale_fibre k A (parameter m d e)).2
  let : Module.Finite A (Cover k (parameter m d e)) := Module.Finite.of_basis basis
  have : IsFinite (Z).hom := (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap A (Cover k (parameter m d e))))).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  let u := (prod.fst : V ⨯ Z ⟶ V)
  have : IsFinite u.left := MorphismProperty.of_isPullback (P := @IsFinite) (coverProduct_isPullback V Z).flip inferInstance
  rw [← MorphismProperty.Over.w u]
  infer_instance

def modTwoProductCoverIso :
    modTwoCoverHom m d e k ≅ coverPermutationSheaf Λ (modTwoProductCover m d e k) := by
  apply Classical.choice
  have : Module.Free A (layer).Carrier := Module.Free.of_basis (layer).basis.some
  have : Module.Finite A (layer).Carrier := Module.Finite.of_basis (layer).basis.some
  obtain ⟨D,_,_,_,_,etD,split⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale
    (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := (layer).Carrier))
  obtain ⟨n,⟨b⟩⟩ := split.nonempty_algEquiv_fun
  let sec := fun i : Fin n ↦ siteMap (layer).etale etD (sheetSection b i)
  let mat := coverMatrixIso_of_sheets Λ V Z (T := AffineEtaleStalk.siteObject A D etD)
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat («A» := A) (B := D)) sec
    (fun x y ↦ (sheetSection_geometricPoints b (layer).etale etD (geometricPoint x) y).surjective)
  exact ⟨modTwoSameCoefficientCoverIso m d e k ≪≫ mat.symm⟩

/-- Only the permutation coefficients of the indicated finite étale
product remain in the mod-two compact-detection question. -/
theorem modTwoDetection_of_productCover (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
    (odd : ringChar k ≠ 2) (trace : compactTopDetected C.j (coverPermutationSheaf Λ (modTwoProductCover m d e k))) :
    TopDualDetectionAt (k := k) m d e C 1 :=
  let h := modTwoProductCoverIso m d e k
  modTwoDetection_of_actualCovers m d e k C odd (compactTopDetected_retract C.j ⟨h.hom,h.inv,h.hom_inv_id⟩ trace)

variable (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "U₀" => Spec (CommRingCat.of A)
local notation "L" => (constantSheaf (U₀).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "H₂" M:arg => moduleCohomology ((extensionByZero C.j Λ).obj M) 2
local notation "Y" => modTwoProductCover m d e k

/-- Constant-coefficient top traces on the components, with their
finite-cover transfer formula, suffice for the actual twisted dual. -/
theorem modTwoDetection_of_componentTraces (odd : ringChar k ≠ 2)
    {I : Type} (pieces properPieces : I → Scheme.{0}) (j : ∀ i, pieces i ⟶ properPieces i) [∀ i, IsOpenImmersion (j i)]
    (T : Type) [AddCommGroup T] (traceBase : H₂ L →+ T)
    (component : I → (L).obj.obj (op Y))
    (split : ↑(H₂ (coverPermutationSheaf Λ Y)) ≃+ (∀ i, moduleCohomology ((extensionByZero (j i) Λ).obj
      ((constantSheaf (pieces i).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))) 2))
    (trace : ∀ i, moduleCohomology ((extensionByZero (j i) Λ).obj
      ((constantSheaf (pieces i).smallEtaleTopology (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ))) 2 →+ T)
    (injective : ∀ i, Function.Injective (trace i))
    (transfer : ∀ x i, traceBase (compactEvaluation C.j ((coverPermutationForms Y L).symm (component i)) 2 x) =
      trace i (split x i)) : TopDualDetectionAt (k := k) m d e C 1 :=
  modTwoDetection_of_productCover m d e k C odd
    (compactTopDetected_of_coverTraces C.j Y pieces properPieces j T traceBase component split trace injective transfer)

end DimensionGrowth.FixedSquareEllipticOpen
