/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierDescendedCurveEuler
import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLinearGenericStalk
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveRestrictedCharacters
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierSubgroupPermutationCover
import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Torsion.EllipticPencilPunctureSwan

/-! Grothendieck–Ogg–Shafarevich for a finite local system on the geometric
punctured coordinate line, without choosing an integral lift of the system. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Stacks.EtaleCohomology
open Stacks.ConstantSheaf
open scoped ZeroObject MatrixGroups TensorProduct Classical WithZero ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen EtaleCompactSections ArtinSchreierInfinity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option quotPrecheck false

private theorem zeroSheaf_of_zeroGeneric {S K V : Type} [Field S] [Field K] [Finite S] [CharP S 2]
    [AddCommGroup V] [Module S V] [Subsingleton V] {U : Scheme.{0}} [IrreducibleSpace U]
    {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j] {ρ : Representation S (GeometricGroup K) V}
    (A : GenericCurveLocalSystem K j ρ) : IsZero A.F := by
  let Z : Sheaf U.smallEtaleTopology (ModuleCat.{0} S) := 0
  have hz : IsZero Z := isZero_zero _
  let L := sheafCompose U.smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} S)
  have : (ftlcProperty U S).IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have l : ftlcProperty U S (liftedResidualSystem Z) := (ftlcProperty U S).prop_of_isZero (L.map_isZero hz)
  let Φ := (Scheme.pointSmallEtale (curveGeometricGenericPoint K j).hom).sheafFiber (A := ModuleCat.{0} S)
  have : Subsingleton (Φ.obj Z) := ModuleCat.subsingleton_of_isZero (Φ.map_isZero hz)
  let B := genericCurveSystemOfStalk K j Z l ρ (LinearEquiv.ofSubsingleton (R := S) _ _) (fun _ _ ↦ Subsingleton.elim _ _)
  exact hz.of_iso (A.nonempty_iso B).some

variable {k : Type} [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
local notation "K" => Alg k
local notation "F₀" => RatFunc (Alg k)
local notation "Ω" => GenericPoint (Alg k)
local notation "j" => (coordinatePuncturedLine (Alg k) P).ι
local notation "κ" => IsLocalRing.ResidueField ℤ_[2]
variable (O : P → ValuationSubring (GenericPoint (Alg k)))
    (above : ∀ x : P, (O x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) = (parameterPlace x.val).valuationSubring)
local instance : Finite (κ) := Finite.of_injective _ (PadicInt.residueField (p := 2)).injective
local instance : CharP (κ) 2 := ((PadicInt.residueField (p := 2)).toRingHom.charP_iff (PadicInt.residueField (p := 2)).injective 2).mpr inferInstance

-- The covering theorem packages its marked curve and residue field using a lattice.
-- The zero lattice supplies this indexing data for every unramified finite cover.
private def zeroData : EtaleData where
  rank := fun _ _ _ _ ↦ 0
  weightRank := fun _ _ _ _ _ ↦ 0
  lisse := fun _ _ _ _ ↦ True
  eigenvalues := fun _ _ _ _ _ ↦ 0
  specialization := fun _ _ _ _ _ ↦ ⟨0,0,0⟩
  complex := fun _ _ _ _ ↦ Unit
  perverse := fun _ ↦ True
  simplePerverse := fun _ ↦ True
  fourier := fun _ x ↦ x
  curveSystem := fun _ _ _ _ ↦ Unit
  curveRank := fun _ ↦ 0
  curveCompactRank := fun _ _ ↦ 0
  swan := fun _ _ ↦ 0

include O above in
private def zeroReduction (odd : ringChar k ≠ 2) : CurveReduction zeroData (k := k) (P := P) () := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let σ : GeometricGroup (K) →* GL (Fin 0) ℤ_[2] := 1
  let C : CochainComplex (ModuleCat.{0} ℤ_[2]) ℤ := 0
  have z : IsZero C := isZero_zero _
  have terms (i) : Subsingleton (C.X i) := ModuleCat.subsingleton_of_isZero ((HomologicalComplex.eval _ _ i).map_isZero z)
  letI := terms
  refine binaryMatrixCurveReduction (k := k) (P := P) zeroData () (p := ringChar k) odd.symm σ continuous_const (O)
    above rfl ?_ C (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) ?_ ?_
  · intro x
    simp [upperSwan,inertiaFixedCodim,finrank_zero_of_subsingleton,zeroData]
  · exact (Set.finite_empty (α := ℤ)).subset (fun i hi ↦ (hi (ModuleCat.isZero_of_subsingleton _)).elim)
  · intro i
    have zi := (((ModuleCat.extendScalars (algebraMap ℤ_[2] Coeff)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} Coeff) _ i).map_isZero z)
    have : Subsingleton ((specializeComplex (algebraMap ℤ_[2] Coeff) C).homology i) := ModuleCat.subsingleton_of_isZero zi
    simp [zeroData, finrank_zero_of_subsingleton]

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free CurveReduction.finite
private theorem zeroDescent (odd : ringChar k ≠ 2) : DescendedCurveCohomology (zeroReduction P O above odd) := by
  let τ := extendLattice (κ) (matrixRepresentation (1 : GeometricGroup (K) →* GL (Fin 0) ℤ_[2]))
  have ker : (curveGenericMonodromy (K) (j)).toMonoidHom.ker ≤ τ.ker := fun _ _ ↦ Subsingleton.elim _ _
  have cnt (v) : IsOpen {g | τ g v = v} := by
    rw [show {g | τ g v = v} = Set.univ from Set.eq_univ_of_forall (fun _ ↦ Subsingleton.elim _ _)]
    exact isOpen_univ
  refine ⟨above,ker,cnt,?_,?_⟩
  · intro d
    let T := (zeroReduction P O above odd).descendedSystem (j) ker cnt
    have : Subsingleton ((IsLocalRing.ResidueField (zeroReduction P O above odd).R) ⊗[(zeroReduction P O above odd).R] (zeroReduction P O above odd).V) := inferInstanceAs (Subsingleton ((κ) ⊗[ℤ_[2]] (Fin 0 → ℤ_[2])))
    have zT : IsZero ((fourierCompactModuleFunctor (j) (κ) d.val).obj T.F) := (fourierCompactModuleFunctor (j) (κ) d.val).map_isZero (zeroSheaf_of_zeroGeneric T)
    have z := (((ModuleCat.extendScalars (IsLocalRing.residue ℤ_[2])).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor _ _ (d.val : ℤ)).map_isZero (isZero_zero _))
    change Nonempty (_ ≃ₗ[κ] (fourierCompactModuleFunctor (j) (κ) d.val).obj T.F)
    exact ⟨(z.isoZero ≪≫ zT.isoZero.symm).toLinearEquiv⟩
  · intro i _
    exact (((ModuleCat.extendScalars (IsLocalRing.residue ℤ_[2])).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor _ _ i).map_isZero (isZero_zero _))

omit [Fintype k] in
private theorem kernelField {S V : Type} [Field S] [AddCommGroup V] [Module S V] [Finite V]
    (ρ : Representation S (GeometricGroup (Alg k)) V) (lisse : ∀ v, IsOpen {g | ρ g v = v}) :
    ∃ (N : FiniteGaloisIntermediateField (F₀) (Ω)) (τ : Representation S (Gal(N/(F₀))) V),
      τ.comp (AlgEquiv.restrictNormalHom N) = ρ ∧
      (AlgEquiv.restrictNormalHom (F := F₀) (K₁ := Ω) N).ker = ρ.ker := by
  have op : IsOpen (ρ.ker : Set (GeometricGroup (K))) := by
    have eq : (ρ.ker : Set (GeometricGroup (K))) = ⋂ v, {g | ρ g v = v} := by
      ext g; change ρ g = 1 ↔ _; rw [LinearMap.ext_iff,Set.mem_iInter]; rfl
    rw [eq]; exact isOpen_iInter_of_finite lisse
  let H : ClosedSubgroup (GeometricGroup (K)) := ⟨ρ.ker,ρ.ker.isClosed_of_isOpen op⟩
  let M := IntermediateField.fixedField H.toSubgroup
  have fix : M.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional (F₀) M := (InfiniteGalois.isOpen_iff_finite M).mp (fix ▸ op)
  have : H.toSubgroup.Normal := inferInstanceAs ρ.ker.Normal
  let N : FiniteGaloisIntermediateField (F₀) (Ω) := {M with finiteDimensional := inferInstance, isGalois := inferInstance}
  let f : GeometricGroup (K) →* Gal(N/(F₀)) := AlgEquiv.restrictNormalHom N
  have ker : f.ker = ρ.ker := (IntermediateField.restrictNormalHom_ker M).trans fix
  let e := QuotientGroup.quotientKerEquivOfSurjective f (AlgEquiv.restrictNormalHom_surjective _)
  refine ⟨N,(QuotientGroup.lift f.ker ρ ker.le).comp e.symm.toMonoidHom,MonoidHom.ext (fun g ↦ ?_),ker⟩
  change QuotientGroup.lift f.ker ρ ker.le (e.symm (f g)) = ρ g
  rw [← show e (QuotientGroup.mk g) = f g from rfl,e.symm_apply_apply]; rfl

variable {V : Type} [AddCommGroup V]
include above in
private theorem primeResidueEuler [Module (κ) V] [FiniteDimensional (κ) V]
    (ρ : Representation (κ) (GeometricGroup (K)) V) (A : GenericCurveLocalSystem (K) (j) ρ)
    (odd : ringChar k ≠ 2) :
    let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
    A.eulerPoincare (O ∘ (coordinatePunctureEquiv (K) P).symm) := by
  have : Finite V := Module.finite_of_finite (κ)
  obtain ⟨desc,op⟩ := (genericCurveLocalSystem_iff (K) (j) ρ).mp ⟨A⟩
  obtain ⟨N,τ,factor,ker⟩ := kernelField ρ op
  let f : GeometricGroup (K) →* Gal(N/(F₀)) := AlgEquiv.restrictNormalHom N
  choose w hw place using fun x : P ↦ normalizeAt (parameterPlace x.val) (parameterPlace_surjective x.val)
    ((O x).comap (algebraMap N (Ω))) (levelAbove (O x) N (parameterPlace x.val) (above x))
  let Q := zeroReduction P O above odd
  let D := zeroDescent P O above odd
  have : Subsingleton ((IsLocalRing.ResidueField Q.R) ⊗[Q.R] Q.V) := inferInstanceAs (Subsingleton ((κ) ⊗[ℤ_[2]] (Fin 0 → ℤ_[2])))
  let C : CommonConductorCover Q := ⟨N,w,hw,fun x ↦ (place x).symm,fun _ _ ↦ Subsingleton.elim _ _⟩
  let B := FDRep.of τ
  have h : f.ker = ρ.ker := ker
  have lift : GenericCurveLocalSystem (K) (j) (τ.comp f) := factor ▸ A
  let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
  have formula := C.quotientEulerPoincare D (desc.trans h.ge) odd B lift
  change lift.eulerPoincare ((O) ∘ (coordinatePunctureEquiv (K) P).symm) at formula
  have transfer {α β : Representation (κ) (GeometricGroup (K)) V} (eq : α = β)
      (Y : GenericCurveLocalSystem (K) (j) α) (Z : GenericCurveLocalSystem (K) (j) β)
      (hY : Y.eulerPoincare (O ∘ (coordinatePunctureEquiv (K) P).symm)) :
      Z.eulerPoincare (O ∘ (coordinatePunctureEquiv (K) P).symm) := by
    subst β
    unfold GenericCurveLocalSystem.eulerPoincare at hY ⊢
    rwa [Z.compactEuler_eq Y]
  exact transfer factor lift A formula

include above in
/-- On a geometric coordinate line of odd characteristic the compact Euler
characteristic of every finite-characteristic-two local system is its generic
rank times the Euler characteristic of the open minus the sum of its Swan
conductors. Each prolongation is indexed by its original puncture. -/
theorem GenericCurveLocalSystem.markedEulerPoincare {S : Type} [Field S] [Finite S] [CharP S 2]
    [Module S V] [FiniteDimensional S V] (ρ : Representation S (GeometricGroup (K)) V)
    (A : GenericCurveLocalSystem (K) (j) ρ) (odd : ringChar k ≠ 2) :
    let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
    A.eulerPoincare (O ∘ (coordinatePunctureEquiv (K) P).symm) := by
  let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
  let : Algebra (κ) S := ((ZMod.castHom (by decide : 2 ∣ 2) S).comp (PadicInt.residueField (p := 2)).toRingHom).toAlgebra
  let := Module.restrictScalars (κ) S V
  let := IsScalarTower.restrictScalars (κ) S V
  have : Finite V := Module.finite_of_finite S
  have : FiniteDimensional (κ) V := Module.Finite.of_finite
  let τ := residualRestrictScalars (κ) ρ
  obtain ⟨ker,op⟩ := (genericCurveLocalSystem_iff (K) (j) ρ).mp ⟨A⟩
  obtain ⟨B⟩ := (genericCurveLocalSystem_iff (K) (j) τ).mpr ⟨fun _ hg ↦ LinearMap.ext (fun v ↦ LinearMap.congr_fun (ker hg) v),op⟩
  have formula := primeResidueEuler P O above τ B odd
  have rank := A.compactRank_restrictScalars (κ) B
  have euler : (B.compactEuler : ℝ) = (finrank (κ) S : ℝ) * A.compactEuler := by
    unfold GenericCurveLocalSystem.compactEuler moduleCurveEuler
    rw [rank 0,rank 1,rank 2]; push_cast; ring
  unfold GenericCurveLocalSystem.eulerPoincare at formula ⊢
  rw [euler, ← Module.finrank_mul_finrank (κ) S V] at formula
  simp only [τ,coefficientSwan_restrictScalars,ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_mul,← Finset.mul_sum] at formula
  have pos : (0 : ℝ) < finrank (κ) S := by exact_mod_cast (Module.finrank_pos (R := (κ)) (M := S))
  apply mul_left_cancel₀ pos.ne'
  convert formula using 1; ring

include above in
/-- The compact Euler characteristic formula for a curve system whose generic rank,
local Swan conductors and compact Euler characteristic agree with those of a
geometric residue system up to one positive scalar degree. Individual compact
ranks can jump under specialization. -/
theorem curveFormula_of_geometricResidualComparison {S : Type} [Field S] [Finite S] [CharP S 2]
    [Module S V] [FiniteDimensional S V] (E : EtaleData) (L : E.curveSystem k P)
    (ρ : Representation S (GeometricGroup (K)) V) (A : GenericCurveLocalSystem (K) (j) ρ)
    {d : ℕ} (hd : 0 < d) (odd : ringChar k ≠ 2) (rank : finrank S V = d * E.curveRank L)
    (swan : ∀ x : P, coefficientSwan (O x) ρ = ↑(d * E.swan L x))
    (compact : A.compactEuler = (d : ℤ) * ((E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2)) :
    CurveFormula E L := by
  let := Fintype.ofEquiv P (coordinatePunctureEquiv (K) P)
  have h : A.eulerPoincare (O ∘ (coordinatePunctureEquiv (K) P).symm) := A.markedEulerPoincare P O above ρ odd
  unfold GenericCurveLocalSystem.eulerPoincare at h
  have count : Nat.card (punctures (K) (j)) = P.card := (Nat.card_congr (coordinatePunctureEquiv (K) P).symm).trans (by simp)
  rw [← Equiv.sum_comp (coordinatePunctureEquiv (K) P) (fun x ↦ (coefficientSwan ((O ∘ (coordinatePunctureEquiv (K) P).symm) x) ρ).toReal),count,rank,compact] at h
  simp only [Function.comp_apply,Equiv.symm_apply_apply,swan,ENNReal.toReal_mul,ENNReal.toReal_natCast,Nat.cast_mul,
    Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,← Finset.mul_sum] at h
  unfold CurveFormula
  have scaled : (d : ℝ) * ((E.curveCompactRank L 0 : ℝ) - E.curveCompactRank L 1 + E.curveCompactRank L 2) =
      (d : ℝ) * ((E.curveRank L : ℝ) * (2-P.card) - ∑ x : P, (E.swan L x : ℝ)) := by linear_combination h
  exact_mod_cast (mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0) scaled)
end DimensionGrowth.Fourier
