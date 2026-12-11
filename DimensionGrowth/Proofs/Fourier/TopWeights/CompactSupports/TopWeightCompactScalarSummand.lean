/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightScalarEndomorphismRetract
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveCoefficientWeights
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafIntertwinerWeights

/-! Scalar classes in actual compact cohomology with endomorphism coefficients. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [IsNoetherian X.obj] [ConnectedSpace X.obj]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k))
  (j : CompactificationOf (Over.mk f)) (p n : ℕ) [Fact p.Prime] [CharP k p]
  (hcard : Fintype.card k = p^n) (x : GeometricPoint X.obj)
local notation "Γ" => EtaleFundamentalGroup X.obj x
local notation "S" ρ:arg c:arg => LAdicSheaf.representationSheaf B X x ρ c
local notation "V" ρ:arg c:arg i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology
  B X 2 f j (Alg k) (S ρ c) i
local notation "F" ρ:arg c:arg i:arg => (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
  B X 2 f j (Alg k) p n hcard (S ρ c) i).hom

/-- A rational matrix retract induces a Frobenius-equivariant injection on each
compact cohomology group, also when the integral models use different lattices. -/
theorem compactFrobenius_injection_of_matrixRetract {r s : ℕ}
    (ρ : Γ →* GL (Fin r) ℚ_[2]) (σ : Γ →* GL (Fin s) ℚ_[2])
    (hρ : Continuous ρ) (hσ : Continuous σ)
    (A : Matrix (Fin s) (Fin r) ℚ_[2]) (hA : ∀ g, A * (ρ g).val = (σ g).val * A)
    (D : Matrix (Fin r) (Fin s) ℚ_[2]) (hD : ∀ g, D * (σ g).val = (ρ g).val * D)
    (inv : D*A = 1) (i : ℤ) :
    ∃ J : (V ρ hρ i) →ₗ[ℚ_[2]] (V σ hσ i), Function.Injective J ∧
      ∀ v, J ((F ρ hρ i) v) = (F σ hσ i) (J v) := by
  have := compactSpace_etaleFundamentalGroup X.obj x
  let P := (exists_conj_integral ρ hρ).choose
  let Q := (exists_conj_integral σ hσ).choose
  let mρ := integralModel ρ hρ
  let mσ := integralModel σ hσ
  have hP (g : Γ) : (mρ g).val.map (PadicInt.Coe.ringHom (p := 2)) = (P⁻¹ * ρ g * P).val :=
    congrArg Units.val (map_integralModel ρ hρ g)
  have hQ (g : Γ) : (mσ g).val.map (PadicInt.Coe.ringHom (p := 2)) = (Q⁻¹ * σ g * Q).val :=
    congrArg Units.val (map_integralModel σ hσ g)
  obtain ⟨a,I,hI,hIi⟩ := exists_intertwiner_of_map_eq P Q hP hQ A hA
  obtain ⟨b,R,hR,hRi⟩ := exists_intertwiner_of_map_eq Q P hQ hP D hD
  have hRI : R*I = ((2^(b+a):ℕ):ℤ_[2]) • 1 := by
    apply Matrix.map_injective (f := PadicInt.Coe.ringHom (p := 2)) (fun _ _ h ↦ PadicInt.ext h)
    dsimp only
    rw [Matrix.map_mul,hI,hR,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←pow_add,
      conj_mul_conj_eq_one _ _ inv]
    ext u v
    by_cases eq : u = v <;> simp [eq]
    norm_cast
  let e := canonicalFiniteLocallyConstantAbelianSheafEquivalence B X x
  let h₁ := continuous_integralModel ρ hρ
  let h₂ := continuous_integralModel σ hσ
  let m := representationLAdicSheafMap B X x e h₁ h₂ I hIi
  let J := LAdicSheaf.rationalCohomologyMap f j (Alg k) m i
  refine ⟨J,injective_rationalCohomologyMap_representationLAdicSheafMap B X x e f j (Alg k)
    h₁ h₂ I hIi R hRi (b+a) hRI i,fun v ↦ ?_⟩
  have h := congrArg (fun t ↦ ((ModuleCat.extendScalars.{0,0,1}
    (algebraMap ℤ_[2] ℚ_[2])).map t).hom v)
    (LAdicSheaf.geometricCompactlySupportedCohomologyMap_frobenius f j (Alg k) p n hcard m i)
  simp only [Functor.map_comp,ModuleCat.hom_comp] at h
  exact h.symm

/-- The scalar Frobenius eigenspace in any degree injects into the rational
cohomology of End ρ. In particular q^d occurs there whenever it occurs for
the scalar representation in degree 2d. -/
theorem representationEnd_tateEigenvalue_of_scalar {r : ℕ} (ρ : Γ →* GL (Fin r) ℚ_[2])
    (ct : Continuous ρ) (pos : 0 < r) (i : ℤ) (eigenvalue : ℚ_[2])
    (scalar : Module.End.HasEigenvalue (F (1 : Γ →* GL (Fin 1) ℚ_[2]) continuous_const i) eigenvalue) :
    let T := kroneckerRepresentation (contragredient ρ) ρ
    let hT := continuous_kroneckerRepresentation _ _ (continuous_contragredient ct) ct
    Module.End.HasEigenvalue (F T hT i) eigenvalue := by
  intro T hT
  obtain ⟨I,P,hI,hP,retract⟩ := matrixEnd_scalarRetract ρ pos
  obtain ⟨J,inj,comm⟩ := compactFrobenius_injection_of_matrixRetract B X f j p n hcard x
    (1 : Γ →* GL (Fin 1) ℚ_[2]) T continuous_const hT I (fun g ↦ by simpa [T] using (hI g).symm)
    P (fun g ↦ by simpa [T] using hP g) retract i
  obtain ⟨w,eq,nz⟩ := scalar.exists_hasEigenvector.imp fun _ h ↦ Module.End.hasEigenvector_iff.mp h
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=J w)
  refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h ↦ nz (inj (h.trans (map_zero J).symm))⟩
  rw [←comm,Module.End.mem_eigenspace_iff.mp eq,map_smul]

variable [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
  (hp : 2 ≠ p) (E : Type) [Field E] [Algebra ℚ_[2] E] [FiniteDimensional ℚ_[2] E] {d r : ℕ}
  (b : Module.Basis (Fin d) ℚ_[2] E) (ρ : EtaleFundamentalGroup X.obj x →* GL (Fin r) E)
  (ct : Continuous (restrictScalarsRep b ρ))
local notation "T" => kroneckerRepresentation (contragredient ρ) ρ
local notation "ctT" => continuous_restrictScalarsRep_kroneckerRepresentation b
  (continuous_restrictScalarsRep_contragredient b ct) ct
local notation "unitRep" => (1 : Γ →* GL (Fin 1) ℚ_[2])

omit [FiniteDimensional ℚ_[2] E] in
/-- Every nonnegative integer eigenvalue of the scalar sheaf occurs in End of a
positive-rank system over E, in the same degree at every complex embedding.
In degree 2d this transports the constant Tate eigenvalue q^d. -/
theorem coefficientEnd_root_of_scalarEigenvalue (pos : 0 < r) (i : ℤ) (v : ℕ)
    (unitRoot : Module.End.HasEigenvalue (F unitRep continuous_const i) (v : ℚ_[2]))
    (θ : E →+* ℂ) :
    (v : ℂ) ∈ (coefficientCompactPolynomial B X f j p n hcard hp x E b (T) (ctT) θ i).roots := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[2] E).injective
  let σ := restrictScalarsRep b (T)
  obtain ⟨I,P,hI,hP,retract⟩ := restrictScalarsEnd_scalarRetract b pos ρ
  obtain ⟨J,inj,comm⟩ := compactFrobenius_injection_of_matrixRetract B X f j p n hcard x
    (unitRep) σ continuous_const (ctT) I (fun g ↦ by simpa [σ] using (hI g).symm)
    P (fun g ↦ by simpa [σ] using hP g) retract i
  obtain ⟨w,hw⟩ := unitRoot.exists_hasEigenvector
  obtain ⟨eq,nz⟩ := Module.End.hasEigenvector_iff.mp hw
  have act := Module.End.mem_eigenspace_iff.mp eq
  let C := restrictScalarsRepCoefficientSheaf B X x b (T) (ctT)
  let := C.rationalCohomologyModule f j (Alg k) i E
  have := C.rationalCohomologyModule_isScalarTower f j (Alg k) i E (algebraMap_conjIntegralSubring_algebraMap _ _)
  have : FiniteDimensional ℚ_[2] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) C.toLAdicSheaf i) := Deligne.arithmeticCompact_finite B X f j p n hcard hp C.toLAdicSheaf i
  have : FiniteDimensional E (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) C.toLAdicSheaf i) := Module.Finite.of_restrictScalars_finite ℚ_[2] E _
  let F' := C.rationalGeometricCompactlySupportedFrobenius f j (Alg k) i E p n hcard
  let w' : (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X 2 f j (Alg k) C.toLAdicSheaf i) := J w
  have eig : Module.End.HasEigenvalue F' (v : E) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=w')
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_,fun h ↦ nz (inj (h.trans (map_zero J).symm))⟩
    change (F σ (ctT) i) (J w) = (v : E) • w'
    simp only [←comm,act,Nat.cast_smul_eq_nsmul,map_nsmul,w']
  have mapped := Polynomial.IsRoot.map θ ((Module.End.hasEigenvalue_iff_isRoot_charpoly F' (v:E)).mp eig)
  exact (Polynomial.mem_roots (F'.charpoly_monic.map θ).ne_zero).mpr (by simpa only [map_natCast] using mapped)

end DimensionGrowth
