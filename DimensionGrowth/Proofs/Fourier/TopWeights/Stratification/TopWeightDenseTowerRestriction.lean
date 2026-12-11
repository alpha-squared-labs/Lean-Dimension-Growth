/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyInverseImage
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromyRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerDevissage
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightRealizabilityRestriction
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterGalois
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightGaloisCoefficientCompanion

/-! A companion of the actual pulled-back order tower realizes the
restriction of the representation at the original mark. The mark and
the new base point can be unrelated. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
attribute [local irreducible] characterCoefficientField characterOrder
attribute [local instance] moduleCat_hasLimitsOfSize
attribute [local instance 2100] IrreducibleSpace.connectedSpace

section Basepoint
variable {R E : Type} [CommRing R] [Field E] (c : R →+* E)
    {K : Type} [Field K] [Fintype K] {X : Scheme.{0}} [IrreducibleSpace X]
    (hX : IsGeometricallyUnibranch X) (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x z : GeometricPoint X) (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
local instance (W : X.Etale) : HasSheafify (X.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} X.smallEtaleTopology R W
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} c

include hX in
/-- Changing the base point preserves the closed-point polynomial, since
both actions intertwine with Frobenius on the same rationalized stalk. -/
theorem monodromy_closedCharpoly_basepoint
    (lc : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R X.smallEtaleTopology (F.obj m))
    [Module.Finite E (arithmeticMonodromyFraction c x F).V]
    [Module.Finite E (arithmeticMonodromyFraction c z F).V] (v : closedPoints X) :
    ((monodromyMatrixRepresentation (arithmeticMonodromyFraction c x F) (Module.finBasis E _))
      (geometricFrobeniusFamily f x v)).val.charpoly =
    ((monodromyMatrixRepresentation (arithmeticMonodromyFraction c z F) (Module.finBasis E _))
      (geometricFrobeniusFamily f z v)).val.charpoly := by
  let := finite_residueField f v.val v.property
  obtain ⟨e,he⟩ := arithmeticMonodromyFraction_closedFrobenius c hX x F lc f v
  obtain ⟨t,ht⟩ := arithmeticMonodromyFraction_closedFrobenius c hX z F lc f v
  have : Module.Finite E ((rat).obj (F ⋙ (Scheme.pointSmallEtale (geometricPointAt X v.val).hom).sheafFiber)) :=
    Module.Finite.equiv e.toLinearEquiv
  rw [monodromyMatrixRepresentation_charpoly,monodromyMatrixRepresentation_charpoly]
  exact (charpoly_intertwined e _ _ he).trans (charpoly_intertwined t _ _ ht).symm
end Basepoint

private theorem restricted_charpoly_eq {E : Type} [Field E] [Algebra ℚ_[2] E] [IsGalois ℚ_[2] E]
    {l r t : ℕ} (d : Module.Basis (Fin l) ℚ_[2] E)
    (A : Matrix (Fin r) (Fin r) E) (C : Matrix (Fin t) (Fin t) E) (h : A.charpoly = C.charpoly) :
    (restrictScalarsMatrix d A).charpoly = (restrictScalarsMatrix d C).charpoly := by
  apply Polynomial.map_injective (algebraMap ℚ_[2] E) (algebraMap ℚ_[2] E).injective
  simp only [restrictScalarsMatrix_charpoly_conjugates,h]

variable {k K : Type} [Field k] [Fintype k] [Field K] [Fintype K]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) {X : Scheme.{0}} [IrreducibleSpace X]
    (hX : IsGeometricallyUnibranch X) (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (x : GeometricPoint X)
local notation "O" => ↥(characterOrder ι ψ)
local notation "Kχ" => ↥(characterCoefficientField ι ψ)
local notation "Q" => orderToCharacterField ι ψ
local notation "b" => Module.finBasis ℚ_[2] (Kχ)
local notation "i₀" => ι.comp (algebraMap ℚ_[2] Coeff)
local notation "rat" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} (O)) ⥤ _) ⋙ ModuleCat.extendScalars.{0,0,1} (Q)
local instance (W : X.Etale) : HasSheafify (X.smallEtaleTopology.over W) (ModuleCat.{1} (O)) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} X.smallEtaleTopology (O) W
variable (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} (characterOrder ι ψ)))
    (lc : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (characterOrder ι ψ) X.smallEtaleTopology (F.obj m))
local notation "A" z:arg => arithmeticMonodromyFraction (R:=↥(characterOrder ι ψ)) (L:=↥(characterCoefficientField ι ψ)) (X:=X) (Q) (z) F
local notation "ρ" z:arg => monodromyMatrixRepresentation (A z) (Module.finBasis (Kχ) (A z).V)

local notation "pulledAction" j:arg u:arg => arithmeticMonodromyFraction (Q) (u) (F ⋙ etaleModuleInverseImage (O) (j))
local notation "pulledRep" j:arg u:arg => restrictScalarsRep (b) (monodromyMatrixRepresentation
  (pulledAction j u) (Module.finBasis (Kχ) (pulledAction j u).V))
local notation "π" j:arg u:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (j) (u)).toMonoidHom

include hX lc in
/-- The two marked fraction-field spaces have the same dimension even
before either is known to be finite dimensional. -/
theorem characterTowerFraction_pullbackIso {V : Scheme.{0}} [IrreducibleSpace V]
    (hV : IsGeometricallyUnibranch V) (j : V ⟶ X) (u : GeometricPoint V)
    (P : finiteEtaleFiberFunctor (u.map j) ≅ finiteEtaleFiberFunctor x) :
    Nonempty ((A x).V ≅ (pulledAction j u).V) := by
  let z := u.map j
  have := isIso_arithmeticMonodromyTowerToStalk hX x F lc P
  have := isIso_arithmeticMonodromyTowerToStalk hX z F lc (Iso.refl _)
  let a := (rat).mapIso (asIso (arithmeticMonodromyTowerToStalk x F P) ≪≫
    (asIso (arithmeticMonodromyTowerToStalk z F (Iso.refl _))).symm)
  obtain ⟨e,_⟩ := arithmeticMonodromyFraction_inverseImage (Q) hX hV j u F lc
  exact ⟨a ≪≫ e⟩

include hX lc in
/-- On maps preserving the residue fields of closed points, restriction of
the marked representation and monodromy of the inverse-image tower have
the same Frobenius polynomials at every closed point. -/
theorem restrictedCharacterTower_closedCharpoly [Module.Finite (Kχ) (A x).V]
    {V : Scheme.{0}} [IrreducibleSpace V] (hV : IsGeometricallyUnibranch V)
    (j : V ⟶ X) [LocallyOfFiniteType j] (degree : ∀ a : closedPoints V, residueFieldMapDegree j a = 1)
    (u : GeometricPoint V) (P : finiteEtaleFiberFunctor (u.map j) ≅ finiteEtaleFiberFunctor x) :
    ∃ h : Module.Finite (Kχ) (pulledAction j u).V, letI := h
      ∀ v : closedPoints V, let g := geometricFrobeniusFamily (j ≫ f) u v
        ((restrictScalarsRep (b) (ρ x)) ((π j u P) g)).val.charpoly = ((pulledRep j u) g).val.charpoly := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : IsGalois ℚ_[2] (Kχ) := characterCoefficientField_isGalois ι ψ
  let z := u.map j
  let M := pulledAction j u
  have hM : Module.Finite (Kχ) M.V := Module.Finite.equiv
    (characterTowerFraction_pullbackIso ι ψ hX x F lc hV j u P).some.toLinearEquiv
  obtain ⟨e,comm⟩ := arithmeticMonodromyFraction_inverseImage (Q) hX hV j u F lc
  have : Module.Finite (Kχ) (A z).V := Module.Finite.equiv e.symm.toLinearEquiv
  let σ := monodromyMatrixRepresentation M (Module.finBasis (Kχ) M.V)
  let pull := π j u P
  refine ⟨hM,fun v ↦ ?_⟩
  let g := geometricFrobeniusFamily (j ≫ f) u v
  have closed := j.closedPoints_subset_preimage_closedPoints v.property
  let a : closedPoints X := ⟨j.base v.val,closed⟩
  have cmp := coefficientCharpoly_pullback_pow f (j ≫ f) j x u P (ρ x) v closed
  have cmp' := coefficientCharpoly_pullback_pow f (j ≫ f) j z u (Iso.refl _) (ρ z) v closed
  rw [degree v,pow_one] at cmp cmp'
  change ((ρ z) (etaleFundamentalGroupMulEquiv (Iso.refl _) (etaleFundamentalGroupMap j u g))).val.charpoly = _ at cmp'
  rw [etaleFundamentalGroupMulEquiv_refl] at cmp'
  have mid : ((ρ z) (etaleFundamentalGroupMap j u g)).val.charpoly = (σ g).val.charpoly := by
    rw [monodromyMatrixRepresentation_charpoly,show σ = monodromyMatrixRepresentation M (Module.finBasis (Kχ) M.V) from rfl,
      monodromyMatrixRepresentation_charpoly]
    exact charpoly_intertwined e _ _ (comm g)
  have poly : ((ρ x) (pull g)).val.charpoly = (σ g).val.charpoly :=
    cmp.trans ((monodromy_closedCharpoly_basepoint (Q) hX f x z F lc a).trans (cmp'.symm.trans mid))
  exact restricted_charpoly_eq (b) _ _ poly

omit [IrreducibleSpace X] in
private theorem open_residueDegree (V : X.Opens) (a : closedPoints V.toScheme) : residueFieldMapDegree V.ι a = 1 := by
  let := (V.ι.residueFieldMap a.val).hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (V.ι.residueFieldMap a.val))

include hX lc in
/-- A companion of a lisse character-order tower restricts to its
inverse-image tower, with an arbitrary mark on the smaller open. -/
theorem characterTowerRealizable_restrictOpen
    (V : X.Opens) [IrreducibleSpace V.toScheme] (hV : IsGeometricallyUnibranch V.toScheme)
    (u : GeometricPoint V.toScheme) (real : isRealizableCharacterTower ι ψ x f F) :
    isRealizableCharacterTower ι ψ u (V.ι ≫ f) (F ⋙ etaleModuleInverseImage (O) V.ι) := by
  obtain ⟨fin,companion⟩ := real
  let P := (nonempty_finiteEtaleFiberFunctorIso X (u.map V.ι) x).some
  obtain ⟨finite,pol⟩ := restrictedCharacterTower_closedCharpoly ι ψ hX f x F lc hV V.ι (open_residueDegree V) u P
  obtain ⟨m,τ,ct,roots⟩ := iotaRealizable_restrictOpen f x (i₀) _ companion V u P
  refine ⟨finite,m,τ,ct,fun v j ↦ ?_⟩
  rw [←pol v]
  exact roots v j

include ι ψ hX F lc in
/-- One companion of the pulled-back sheaf tower supplies the dense-open
realizability required on the actual arithmetic chart. -/
theorem denseOpenIotaRealizable_of_restrictedCharacterTower
    [Module.Finite (Kχ) (A x).V] (V : X.Opens) (aff : IsAffineOpen V)
    [IrreducibleSpace V.toScheme] (hV : IsGeometricallyUnibranch V.toScheme) (u : GeometricPoint V.toScheme)
    (real : isRealizableCharacterTower ι ψ u (V.ι ≫ f) (F ⋙ etaleModuleInverseImage (O) V.ι)) :
    DenseOpenIotaRealizable f x (i₀) (restrictScalarsRep (b) (ρ x)) := by
  let P := (nonempty_finiteEtaleFiberFunctorIso X (u.map V.ι) x).some
  obtain ⟨hM,m,τ,ct,companion⟩ := real
  obtain ⟨_,pol⟩ := restrictedCharacterTower_closedCharpoly ι ψ hX f x F lc hV V.ι (open_residueDegree V) u P
  refine ⟨V,aff,IrreducibleSpace.toNonempty,inferInstance,u,P,m,τ,ct,fun v j ↦ ?_⟩
  let g := geometricFrobeniusFamily (V.ι ≫ f) u v
  change (i₀) (((((restrictScalarsRep (b) (ρ x)) ((π V.ι u P) g)).val.charpoly) * (τ g).val.charpoly).coeff j) ∈ _
  rw [pol v]
  exact companion v j

end DimensionGrowth.Deligne
