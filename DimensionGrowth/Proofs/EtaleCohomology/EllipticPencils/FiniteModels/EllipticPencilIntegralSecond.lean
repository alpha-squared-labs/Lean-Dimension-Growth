/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilSecondVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralCoverDualForms
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilFirstLattice
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactTrace

/-! Top compact cohomology of the universal coefficient module,
before specializing the finite group ring at an additive character. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Scalar extension carries the rank-one regular module to the regular module. -/
def extendRegularIso {R A : Type} [CommRing R] [CommRing A] (h : R →+* A) :
    (ModuleCat.extendScalars.{0,0,0} h).obj (ModuleCat.of R R) ≅ ModuleCat.of A A := by
  let := h.toAlgebra
  let B := (ModuleCat.restrictScalars h).obj (ModuleCat.of A A)
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let e : A ≃ₗ[A] B := LinearEquiv.refl A A
  exact ((TensorProduct.AlgebraTensorModule.rid R A B).trans e.symm).toModuleIso

section Forms
variable {K : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (k : Type) [Field k] [Fintype k] [Algebra k K]
local notation "A" => Ring m d e
local notation "S" => Spec (CommRingCat.of A)
local notation "J" => (S).smallEtaleTopology
local notation "V" => primitiveTwoCover m d e
local notation "Λ" => Level k 1
local notation "Ext" => Sheaf.composeAndSheafify (J)
  (ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod 2) Λ))
local notation "L" => (constantSheaf (J) (ModuleCat.{0} Λ)).obj (ModuleCat.of Λ Λ)
local notation "T" => (Ext).obj (torsionModuleSheaf m d e 1)
local notation "Z" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "P" => coverPermutationSheaf Λ Z
local notation "Y" => modTwoProductCover m d e k

/-- The incidence of the three nonzero torsion points gives both the
constant summand and its complement over the original group ring. -/
def modTwoExtendedIncidence :
    (Ext).obj (coverPermutationSheaf (ZMod 2) V) ≅ L ⊞ T := by
  let Q := (torsionPointModules m d e 1).presheaf
  let δ := binaryCoverIncidence V Q (primitiveTwoSection m d e)
  let F := presheafToSheaf (J) (ModuleCat.{0} (ZMod 2))
  have w : (J).W δ := by
    apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' S).W_iff _).mpr
    rintro ⟨_,⟨x⟩⟩
    let Ω := SeparableClosure (Scheme.residueField S x)
    let p := geometricPoint x
    let f : A →+* Ω := (Spec.preimage p).hom
    let := f.toAlgebra
    have eq : Spec.map (CommRingCat.ofHom (algebraMap A Ω)) = p := Spec.map_preimage p
    exact Eq.mp (congrArg (fun s : Spec (.of Ω) ⟶ S ↦ IsIso ((Scheme.pointSmallEtale s).presheafFiber.map δ)) eq)
      (primitiveTwo_incidence_fibre m d e Ω)
  have : IsIso (F.map δ) := (GrothendieckTopology.W_iff _ _).mp w
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  let B := (Functor.const (S).Etaleᵒᵖ).obj M
  let G := ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod 2) Λ)
  let F' := F ⋙ Ext
  have : PreservesBinaryBiproduct B Q F' := preservesBinaryBiproduct_of_preservesBinaryCoproduct F'
  let unit : G.obj M ≅ ModuleCat.of Λ Λ := extendRegularIso (algebraMap (ZMod 2) Λ)
  let c := (Sheaf.constantSheafCompComposeAndSheafifyIso (J) G).app M ≪≫
    (constantSheaf (J) (ModuleCat.{0} Λ)).mapIso unit
  exact (Ext).mapIso (asIso (F.map δ)) ≪≫ F'.mapBiprod B Q ≪≫ biprod.mapIso c (Iso.refl _)

/-- All finite-level dual forms at the first precision vanish already over
the universal coefficient ring. The geometric product cover is integral. -/
theorem modTwoGlobalDualForm_zero [NeZero (2:k)] [NeZero (3:k)] (a : levelGlobalDualForm (k := k) m d e 1) :
    a = 0 := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k m d e
  have : Nonempty (Z).left := ⟨(prod.snd : Y ⟶ Z).left (Classical.arbitrary (Y).left)⟩
  have : Finite (Λ) := finite_level k 1
  have odd : ringChar k ≠ 2 := by
    intro h
    have : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  let s := modTwoTwistCoverRetract (k := k) m d e odd
  let h := linearHomSheafCongr (modTwoExtendedIncidence m d e k).symm (Iso.refl P) ≪≫
    modTwoProductCoverIso m d e k
  have zero := splitCoverHom_scalarForms_zero Z Y T h (s.r ≫ a)
  simpa only [← Category.assoc,s.retract,Category.id_comp,Limits.comp_zero] using congrArg (s.i ≫ ·) zero

end Forms

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k)
  ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "D" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ D
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "v" => (Y).hom ≫ (c).j

/-- The arithmetic group with coefficients in the full binary group
ring vanishes in degree two. -/
theorem arithmeticCompactModTwoSecond_zero : Subsingleton (arithmeticCompactLevel m d e 1 2) := by
  have : IsIntegral (Y).left := modTwoProductCover_integral k (inc m) (inc d) (inc e)
  have : Etale (Y).hom := (Y).prop
  obtain ⟨o,van⟩ := integralParameterCover_exists_acyclicPuncture D (U := (Y).left) (Y).hom
  have det := modTwoProductCover_detected_of_singlePuncture m d e o van
  have ambient := ambientPermutationDetected_of_finiteFree (MonoidAlgebra.basis (Multiplicative k) (ZMod 2)) (c).j Y det
  have odd : ringChar k ≠ 2 := by
    intro h
    have : CharP k 2 := ringChar.of_eq h
    exact NeZero.ne (2:k) (CharP.cast_eq_zero k 2)
  have detect := modTwoDetection_of_productCover (inc m) (inc d) (inc e) k (c) odd
    ((productCompactDetection_iff_ambient m d e).mpr ambient)
  let f := geometricArithmeticCompactLevelEquiv m d e 1 2
  apply subsingleton_of_forall_eq (0 : arithmeticCompactLevel m d e 1 2)
  intro x
  apply f.injective
  rw [map_zero]
  apply detect
  intro a
  rw [modTwoGlobalDualForm_zero (inc m) (inc d) (inc e) k a]
  simpa only [zero_smul, Limits.zero_comp, map_zero] using
    (compactEvaluation_scalar (c).j (0 : levelGlobalDualForm (k := k) (inc m) (inc d) (inc e) 1)
      (0 : Level k 1) 2 (f x)).symm

local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "Λ∞" => Integral k
local notation "D₁" => arithmeticCompactDiagram m d e 1
local notation "L₁" => ↑(limit D₁)

/-- Vanishing persists over the full group ring at every precision. -/
theorem arithmeticCompactLevelSecond_zero (n : ℕ) : Subsingleton (arithmeticCompactLevel m d e n 2) := by
  induction n with
  | zero =>
    apply subsingleton_of_forall_eq 0
    intro x
    simpa only [pow_zero, one_smul] using arithmeticCompactLevel_pow_annihilates m d e 0 2 x
  | succ n ih =>
    obtain ⟨i,z,_,h⟩ := compactCoefficient_shortExact (k := k) m d e (C) n
    let S := ShortComplex.mk i (compactIntegralSheafStep m d e (C) n) z
    have s := arithmeticPullback_shortExact (pencilLineProjection k) _ (shortExact_underlyingAbelian S h)
    apply subsingleton_of_forall_eq 0
    intro x
    obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ s x (ih.elim _ 0)
    rw [(arithmeticCompactModTwoSecond_zero m d e).elim y 0, map_zero] at hy
    exact hy.symm

theorem arithmeticCompactIntegralSecond_zero : IsZero (limit (arithmeticCompactDiagram m d e 2)) :=
  (limit.isLimit _).isZero_pt ((arithmeticCompactDiagram m d e 2).isZero_iff.mpr
    fun n ↦ ModuleCat.isZero_iff_subsingleton.mpr (arithmeticCompactLevelSecond_zero m d e n.unop))

/-- Specialization of the integral vanishing includes the trivial character. -/
theorem arithmeticCompactSecond_allCharacters (ι : EllipticArtinSchreier.Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) :=
  (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map_isZero (arithmeticCompactIntegralSecond_zero m d e)

/-- The same vanishing for the tower constructed directly over the geometric open. -/
theorem pencilCompactSecond_allCharacters (ι : EllipticArtinSchreier.Coeff →+* ℂ) (ψ : AddChar k ℂ) :
    IsZero (pencilCompactGroup m d e ι ψ 2) := by
  apply (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).map_isZero
  apply (limit.isLimit _).isZero_pt
  apply (compactIntegralDiagram k (inc m) (inc d) (inc e) (c) 2).isZero_iff.mpr
  intro n
  apply ModuleCat.isZero_iff_subsingleton.mpr
  have := arithmeticCompactLevelSecond_zero m d e n.unop
  exact (geometricArithmeticCompactLevelEquiv m d e n.unop 2).surjective.subsingleton

/-- At every precision each first cohomology class lifts to the integral lattice. -/
theorem arithmeticCompactFirst_surjective (n : ℕ) : Function.Surjective (limit.π D₁ (op n)) :=
  arithmeticCompactFirst_projection_surjective m d e (arithmeticCompactModTwoSecond_zero m d e) n

/-- Reduction of the first cohomology lattice is the actual finite-level group. -/
def arithmeticCompactFirst_reductionEquiv (n : ℕ) :
    (L₁ ⧸ LinearMap.range ((2^n : ℕ) • (LinearMap.id : L₁ →ₗ[Λ∞] L₁))) ≃ₗ[Λ∞]
      arithmeticCompactLevel m d e n 1 :=
  arithmeticCompactFirst_quotientEquiv m d e (arithmeticCompactModTwoSecond_zero m d e) n

end DimensionGrowth.FixedSquareEllipticOpen
