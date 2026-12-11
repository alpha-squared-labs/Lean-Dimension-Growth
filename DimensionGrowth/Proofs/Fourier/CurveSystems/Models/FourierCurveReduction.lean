/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFiniteSwan
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBinaryLine
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierFilteredCurve
public import StacksFrontier.Algebra.Homology.FibreEulerCharacteristicFiniteProjective
public import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Reduction of Euler–Poincaré to finite coefficients on the punctured
projective line. A common perfect complex computes compact cohomology
after either specialization. The same lattice computes the wild conductor. -/

@[expose] public noncomputable section
namespace DimensionGrowth.Fourier
open CategoryTheory CategoryTheory.Limits Module MeasureTheory EllipticArtinSchreier
open scoped ENNReal TensorProduct

abbrev specializeComplex {R S : Type} [CommRing R] [Field S] (φ : R →+* S)
    (C : CochainComplex (ModuleCat.{0} R) ℤ) :=
  ((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj C

/-- The Euler characteristic of a bounded finite free complex agrees in
the coefficient field and in the residue field, including torsion jumps. -/
theorem compactEuler_reduction {R K k : Type} [CommRing R] [Nontrivial R] [Field K] [Field k]
    (φ : R →+* K) (π : R →+* k) (C : CochainComplex (ModuleCat.{0} R) ℤ)
    (free : ∀ i, Module.Free R (C.X i)) (finite : ∀ i, Module.Finite R (C.X i))
    (bounded : {i | ¬ IsZero (C.X i)}.Finite) :
    (specializeComplex φ C).homologyEulerChar = (specializeComplex π C).homologyEulerChar := by
  let := free
  have proj (i) : Module.Projective R (C.X i) := inferInstance
  rw [CochainComplex.homologyEulerChar_extendScalars_eq_finsum_rankAtStalk φ C finite proj bounded,
    CochainComplex.homologyEulerChar_extendScalars_eq_finsum_rankAtStalk π C finite proj bounded]
  simp only [Module.rankAtStalk_eq_finrank_of_free,Pi.natCast_apply]

variable (E : EtaleData) {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}

/-- Geometric comparisons for one of the curve systems of the shared
realization. The residual curve formula is an assertion on its actual
specialized complex and inertia representations. -/
structure CurveReduction (L : E.curveSystem k P) where
  R : Type
  [ring : CommRing R]
  [localRing : IsLocalRing R]
  [coefficients : Algebra R Coeff]
  [residueFinite : Finite (IsLocalRing.ResidueField R)]
  [residueCharacteristic : CharP (IsLocalRing.ResidueField R) 2]
  V : Type
  [additive : AddCommGroup V]
  [moduleSpace : Module R V]
  [free : Module.Free R V]
  [finite : Module.Finite R V]
  ρ : Representation R (GeometricGroup (Alg k)) V
  rank : E.curveRank L = finrank R V
  O : P → ValuationSubring (GenericPoint (Alg k))
  /-- For continuous finite free 2-adic lattices at geometric discrete
  places this field is supplied by `curveWildQuotients`. -/
  wild : ∀ x t, 0 < t → Nonempty (InertiaQuotient ρ (upperAt (RatFunc (Alg k)) (O x) t))
  conductors : ∀ x, (E.swan L x : ℝ≥0∞) = upperSwan (O x) (extendLattice Coeff ρ)
  C : CochainComplex (ModuleCat.{0} R) ℤ
  termFree : ∀ i, Module.Free R (C.X i)
  termFinite : ∀ i, Module.Finite R (C.X i)
  bounded : {i | ¬ IsZero (C.X i)}.Finite
  compact : ∀ i : ℤ, finrank Coeff ((specializeComplex (algebraMap R Coeff) C).homology i) =
    if i = 0 then E.curveCompactRank L 0 else if i = 1 then E.curveCompactRank L 1
    else if i = 2 then E.curveCompactRank L 2 else 0

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {E} {L : E.curveSystem k P} (Q : CurveReduction E L)
local notation "κ" => IsLocalRing.ResidueField Q.R

def CurveReduction.residueSwan (x : P) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, (Set.Ioi (0:ℝ)).indicator (fun u ↦
    (inertiaFixedCodim (extendLattice (κ) Q.ρ) (upperAt (RatFunc (Alg k)) (Q.O x) u) : ℝ≥0∞)) t

def CurveReduction.ResidueFormula : Prop :=
  ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homologyEulerChar : ℝ) =
    (finrank (κ) ((κ) ⊗[Q.R] Q.V) : ℝ)*(2-P.card) - ∑ x : P, (Q.residueSwan x).toReal

/-- Every exact sequence in the actual reduced generic fibre gives
an additive conductor at each puncture. The unit-order quotients of
the integral lattice furnish all the averaging operators. -/
theorem CurveReduction.residueSwan_exact (x : P) {A B : Type}
    [AddCommGroup A] [Module (κ) A] [FiniteDimensional (κ) A]
    [AddCommGroup B] [Module (κ) B] [FiniteDimensional (κ) B]
    (ρ : Representation (κ) (GeometricGroup (Alg k)) A) (τ : Representation (κ) (GeometricGroup (Alg k)) B)
    (f : A →ₗ[κ] (κ) ⊗[Q.R] Q.V) (g : (κ) ⊗[Q.R] Q.V →ₗ[κ] B)
    (ef : ∀ h a, f (ρ h a) = extendLattice (κ) Q.ρ h (f a))
    (eg : ∀ h a, g (extendLattice (κ) Q.ρ h a) = τ h (g a))
    (inj : Function.Injective f) (ex : Function.Exact f g) (onto : Function.Surjective g) :
    Q.residueSwan x = coefficientSwan (Q.O x) ρ + coefficientSwan (Q.O x) τ :=
  coefficientSwan_exact (Q.O x) ρ (extendLattice (κ) Q.ρ) τ f g ef eg inj ex onto
    (fun t h ↦ ⟨(Q.wild x t h).some.extendScalars (κ)⟩)

/-- A lisse residual representation of the geometric generic group
factors through one finite Galois extension, simultaneously for all
punctures. It suffices that each residual vector have open stabilizer. -/
theorem CurveReduction.finiteResidualMonodromy
    (lisse : ∀ v, IsOpen {g | extendLattice (κ) Q.ρ g v = v}) :
    ∃ (D : FiniteGaloisIntermediateField (RatFunc (Alg k)) (GenericPoint (Alg k)))
      (τ : Representation (κ) (Gal(D/(RatFunc (Alg k)))) ((κ) ⊗[Q.R] Q.V)),
      τ.comp (AlgEquiv.restrictNormalHom D) = extendLattice (κ) Q.ρ := by
  have : Finite ((κ) ⊗[Q.R] Q.V) :=
    Finite.of_injective (finBasis (κ) ((κ) ⊗[Q.R] Q.V)).equivFun (LinearEquiv.injective _)
  exact finiteMonodromy_of_openStabilizers _ lisse

open scoped WithZero in
/-- A finite Galois quotient of the residual local system bounds the
Swan conductor of the original puncture for any extension of its place. -/
theorem CurveReduction.residueSwan_le_quotient (x : P)
    (D : FiniteGaloisIntermediateField (RatFunc (Alg k)) (GenericPoint (Alg k)))
    (w : Valuation D ℤᵐ⁰) (place : (Q.O x).comap (algebraMap D (GenericPoint (Alg k))) = w.valuationSubring)
    {W : Type} [AddCommGroup W] [Module (κ) W] [FiniteDimensional (κ) W]
    (τ : Representation (κ) (Gal(D/(RatFunc (Alg k)))) W)
    (e : (extendLattice (κ) Q.ρ).Equiv (τ.comp (AlgEquiv.restrictNormalHom D))) :
    Q.residueSwan x ≤ quotientUpperSwan (RatFunc (Alg k)) w τ :=
  coefficientSwan_le_quotient _ D w place τ e

open scoped WithZero in
/-- Read the conductor in a finite Galois quotient of the actual residual
representation. Compatibility is needed only at the positive upper groups
of the chosen prolongation at this puncture. -/
theorem CurveReduction.residueSwan_eq_quotient (x : P)
    (D : IntermediateField (RatFunc (Alg k)) (GenericPoint (Alg k))) (normal : Normal (RatFunc (Alg k)) D)
    (w : Valuation D ℤᵐ⁰) {W : Type} [AddCommGroup W] [Module (κ) W]
    (τ : Representation (κ) (Gal(D/(RatFunc (Alg k)))) W)
    (e : (extendLattice (κ) Q.ρ).Equiv (τ.comp (ArtinSchreierInfinity.restriction D normal)))
    (image : ∀ t : ℝ, 0 < t → (upperAt (RatFunc (Alg k)) (Q.O x) t).map
      (ArtinSchreierInfinity.restriction D normal) = ArtinSchreierInfinity.upperGroup (RatFunc (Alg k)) w t) :
    Q.residueSwan x = quotientUpperSwan (RatFunc (Alg k)) w τ := by
  apply lintegral_congr
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos),inertiaFixedCodim_quotient τ _ e,
      image _ pos]
  · simp only [Set.indicator_of_notMem (fun h ↦ pos (Set.mem_Ioi.mp h))]

private theorem euler_three {F : Type} [Field F] (C : CochainComplex (ModuleCat.{0} F) ℤ)
    (r : ℕ → ℕ) (ranks : ∀ i : ℤ, finrank F (C.homology i) =
      if i = 0 then r 0 else if i = 1 then r 1 else if i = 2 then r 2 else 0) :
    C.homologyEulerChar = (r 0 : ℤ) - r 1 + r 2 := by
  let I : Finset ℤ := {0,1,2}
  have support : GradedObject.finrankSupport (fun i ↦ C.homology i) ⊆ I := by
    apply (GradedObject.finrankSupport_subset_iff ..).mpr
    intro i outside
    have ne : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by simpa [I] using outside
    simp [ranks,ne.1,ne.2.1,ne.2.2]
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset C I support]
  have sign := Int.negOnePow_even 2 (by decide)
  norm_num [I,ranks,ComplexShape.χ,ComplexShape.eulerCharSignsUpInt,sign]
  ring

theorem CurveReduction.residueFormula_iff_curveFormula : Q.ResidueFormula ↔ CurveFormula E L := by
  have ch := euler_three _ _ Q.compact
  have m := compactEuler_reduction (algebraMap Q.R Coeff) (IsLocalRing.residue Q.R) Q.C
    Q.termFree Q.termFinite Q.bounded
  have hsw (x : P) : Q.residueSwan x = (E.swan L x : ℝ≥0∞) := by
    rw [Q.conductors]
    exact (upperSwan_reduction (Q.O x) Q.ρ (κ) (Q.wild x)).symm
  unfold CurveReduction.ResidueFormula CurveFormula
  rw [← m,ch,Module.finrank_baseChange,←Q.rank]
  simp only [hsw,ENNReal.toReal_natCast]
  constructor <;> intro h <;> exact_mod_cast h

theorem CurveReduction.curveFormula (residual : Q.ResidueFormula) : CurveFormula E L :=
  Q.residueFormula_iff_curveFormula.mp residual

/-- An unramified positive inertia group contributes zero to the integral. -/
theorem CurveReduction.residueSwan_eq_zero (x : P) (tame : ∀ t : ℝ, 0 < t →
    ∀ g : upperAt (RatFunc (Alg k)) (Q.O x) t, ∀ v, extendLattice (κ) Q.ρ g v = v) :
    Q.residueSwan x = 0 := by
  unfold CurveReduction.residueSwan
  rw [← lintegral_zero (μ := volume) (α := ℝ)]
  apply lintegral_congr
  intro t
  by_cases pos : 0 < t
  · let I := upperAt (RatFunc (Alg k)) (Q.O x) t
    have fixed : Representation.invariants ((extendLattice (κ) Q.ρ).comp I.subtype) = ⊤ :=
      eq_top_iff.mpr (fun v _ g ↦ tame t pos g v)
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr pos)]
    change (↑(finrank (κ) _ - finrank (κ) (Representation.invariants ((extendLattice (κ) Q.ρ).comp I.subtype))) : ℝ≥0∞) = 0
    rw [fixed,finrank_top,Nat.sub_self,Nat.cast_zero]
  · exact Set.indicator_of_notMem (fun h ↦ pos (Set.mem_Ioi.mp h)) _


/-- A unipotent positive-inertia action on the actual residual lattice
is trivial. Its order divides both the odd inertia-quotient order and
a power of the coefficient characteristic. -/
theorem CurveReduction.residualInertia_eq_one_of_unipotent (x : P) {t : ℝ} (pos : 0 < t)
    (g : upperAt (RatFunc (Alg k)) (Q.O x) t)
    (unipotent : IsNilpotent (extendLattice (κ) Q.ρ g.val - 1)) :
    extendLattice (κ) Q.ρ g.val = 1 := by
  let W := (κ) ⊗[Q.R] Q.V
  rcases subsingleton_or_nontrivial (Module.End (κ) W) with zero | nontrivial
  · exact Subsingleton.elim _ _
  have : CharP (Module.End (κ) W) 2 :=
    charP_of_injective_algebraMap (algebraMap (κ) (Module.End (κ) W)).injective 2
  obtain ⟨I⟩ := Q.wild x t pos
  let := I.group
  let := I.finite
  let := I.unit
  let M := extendLattice (κ) Q.ρ g.val
  have invert : IsUnit (Fintype.card I.H : Q.R) := isUnit_of_invertible _
  have odd : Nat.Coprime 2 (Fintype.card I.H) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro even
    have nz := (IsLocalRing.residue_ne_zero_iff_isUnit _).2 invert
    rw [map_natCast] at nz
    exact nz ((CharP.cast_eq_zero_iff (κ) 2 _).mpr even)
  have qi : M = extendLattice (κ) I.action (I.π g) := congrArg (Module.End.baseChangeHom Q.R (κ) Q.V) (I.factors g)
  have integralOrder : M ^ Fintype.card I.H = 1 := by
    rw [qi, ← map_pow, pow_card_eq_one, map_one]
  obtain ⟨a,ha⟩ := unipotent
  have killed : (M-1)^(2^a) = 0 := pow_eq_zero_of_le (Nat.lt_two_pow_self.le) ha
  have binaryOrder : M^(2^a) = 1 := by
    rw [sub_pow_char_pow_of_commute (R := Module.End (κ) W) 2 a (Commute.one_right M),one_pow,sub_eq_zero] at killed
    exact killed
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (odd.pow_left a)
    (orderOf_dvd_of_pow_eq_one binaryOrder) (orderOf_dvd_of_pow_eq_one integralOrder))

/-- Residually unipotent wild inertia contributes zero to Swan in both
coefficient fields of the common integral model. -/
theorem CurveReduction.swan_eq_zero_of_residualUnipotent (x : P)
    (unipotent : ∀ t : ℝ, 0 < t → ∀ g : upperAt (RatFunc (Alg k)) (Q.O x) t,
      IsNilpotent (extendLattice (κ) Q.ρ g.val - 1)) :
    E.swan L x = 0 := by
  have reduced := Q.residueSwan_eq_zero x (fun t ht g v ↦
    LinearMap.congr_fun (Q.residualInertia_eq_one_of_unipotent x ht g (unipotent t ht g)) v)
  have eq : (E.swan L x : ℝ≥0∞) = Q.residueSwan x := (Q.conductors x).trans
    (upperSwan_reduction (Q.O x) Q.ρ (κ) (Q.wild x))
  exact_mod_cast eq.trans reduced

/-- A compact comparison in the three curve degrees computes the full
Euler characteristic of the residual complex. -/
theorem CurveReduction.residualCompactEuler (r : ℕ → ℕ)
    (low : ∀ d : Fin 3, finrank (κ) ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) = r d.val)
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    (specializeComplex (IsLocalRing.residue Q.R) Q.C).homologyEulerChar = (r 0 : ℤ) - r 1 + r 2 := by
  let C := specializeComplex (IsLocalRing.residue Q.R) Q.C
  have ranks (i : ℤ) : finrank (κ) (C.homology i) =
      if i = 0 then r 0 else if i = 1 then r 1 else if i = 2 then r 2 else 0 := by
    split_ifs with h₀ h₁ h₂
    · subst i; exact low 0
    · subst i; exact low 1
    · subst i; exact low 2
    · have := ModuleCat.isZero_iff_subsingleton.mp (off i (by omega))
      exact finrank_zero_of_subsingleton
  exact euler_three C r ranks

private theorem CurveReduction.curveFormula_of_tameEuler (r : ℕ → ℕ)
    (tame : ∀ x t, 0 < t → ∀ g : upperAt (RatFunc (Alg k)) (Q.O x) t,
      ∀ v, extendLattice (κ) Q.ρ g v = v)
    (low : ∀ d : Fin 3, finrank (κ) ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) = r d.val)
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i))
    (euler : (r 0 : ℤ) - r 1 + r 2 = (finrank (κ) ((κ) ⊗[Q.R] Q.V) : ℤ) * (2 - P.card)) :
    CurveFormula E L := by
  apply Q.curveFormula
  unfold CurveReduction.ResidueFormula
  simp only [Q.residueSwan_eq_zero _ (tame _),ENNReal.toReal_zero,Finset.sum_const_zero,sub_zero]
  rw [Q.residualCompactEuler r low off]
  exact_mod_cast euler

open AlgebraicGeometry in
/-- GOS for a system whose reduction is a constant local system on the
original punctured line. The comparison is on cohomology, and positive
inertia is tested on the reduced lattice itself. -/
theorem CurveReduction.curveFormula_of_constant [NeZero (2 : Alg k)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine (Alg k)) [IsOpenImmersion j]
    [Nonempty U] [PreirreducibleSpace U] (boundary : P ≃ punctures (Alg k) j)
    (tame : ∀ x t, 0 < t → ∀ g : upperAt (RatFunc (Alg k)) (Q.O x) t,
      ∀ v, extendLattice (κ) Q.ρ g v = v)
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      constantCompactGroup j (ModuleCat.of (κ) ((κ) ⊗[Q.R] Q.V)) d.val))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L := by
  let N := ModuleCat.of (κ) ((κ) ⊗[Q.R] Q.V)
  have : Finite (punctures (Alg k) j) := Finite.of_equiv P boundary
  apply Q.curveFormula_of_tameEuler (fun d ↦ finrank (κ) (constantCompactGroup j N d)) tame
    (fun d ↦ (low d).some.finrank_eq) off
  simpa only [← Nat.card_congr boundary,Nat.card_eq_fintype_card,Fintype.card_coe]
    using constantCurveEuler (Alg k) j (κ) N

open AlgebraicGeometry Stacks.EtaleCohomology in
/-- The integral curve formula for a residual sheaf admitting successive
constant binary quotients. Its geometric stalk fixes the rank and its
compact cohomology is compared to the actual specialized complex. -/
theorem CurveReduction.curveFormula_of_filteredResidual [NeZero (2 : Alg k)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine (Alg k)) [IsOpenImmersion j] [IrreducibleSpace U]
    (boundary : P ≃ punctures (Alg k) j) (Φ : U.smallEtaleTopology.Point.{0})
    (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} (κ))) {n : ℕ}
    (filt : HasConstantFiltration (AddCommGrpCat.of (ULift.{1} (ZMod 2))) n (liftedCurveAbelian F))
    (rank : finrank (κ) ((Φ.sheafFiber (A := ModuleCat.{0} (κ))).obj F) = finrank Q.R Q.V)
    (unipotent : ∀ x t, 0 < t → ∀ g : upperAt (RatFunc (Alg k)) (Q.O x) t,
      IsNilpotent (extendLattice (κ) Q.ρ g.val - 1))
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      (fourierCompactModuleFunctor j (κ) d.val).obj F))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L := by
  have : Finite (punctures (Alg k) j) := Finite.of_equiv P boundary
  apply Q.curveFormula_of_tameEuler (fun d ↦ finrank (κ) ((fourierCompactModuleFunctor j (κ) d).obj F))
    (fun x t ht g v ↦ LinearMap.congr_fun (Q.residualInertia_eq_one_of_unipotent x ht g (unipotent x t ht g)) v)
    (fun d ↦ (low d).some.finrank_eq) off
  simpa only [← Nat.card_congr boundary,Nat.card_eq_fintype_card,Fintype.card_coe,rank,Module.finrank_baseChange]
    using filteredModuleCurveEuler (Alg k) j F Φ filt

open AlgebraicGeometry in
/-- Trivial monodromy of the actual residual local system gives the
compact Euler characteristic in arbitrary rank. At each puncture, positive
inertia on the given lattice need only be unipotent after reduction. -/
theorem CurveReduction.curveFormula_of_trivialResidualMonodromy [NeZero (2 : Alg k)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine (Alg k)) [IsOpenImmersion j] [IrreducibleSpace U]
    (boundary : P ≃ punctures (Alg k) j)
    (x : GeometricPoint U) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} (κ)))
    (lisse : ftlcProperty U (κ) (liftedResidualSystem F))
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank Q.R Q.V)
    (trivial : ∀ σ, ((monodromyAction x).obj (liftedResidualSystem F).obj).ρ σ = 1)
    (unipotent : ∀ y t, 0 < t → ∀ g : upperAt (RatFunc (Alg k)) (Q.O y) t,
      IsNilpotent (extendLattice (κ) Q.ρ g.val - 1))
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      (fourierCompactModuleFunctor j (κ) d.val).obj F))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L := by
  let N := ModuleCat.of (κ) ((κ) ⊗[Q.R] Q.V)
  have size : finrank (κ) N = finrank Q.R Q.V := Module.finrank_baseChange
  obtain ⟨e⟩ := smallSystem_constant_of_trivialMonodromy (puncturedLine_unibranch (Alg k) j)
    x F lisse N (rank.trans size.symm) trivial
  apply Q.curveFormula_of_constant j boundary _ (fun d ↦
    ⟨(low d).some.trans ((fourierCompactModuleFunctor j (κ) d.val).mapIso e).toLinearEquiv⟩) off
  intro y t ht g v
  exact LinearMap.congr_fun (Q.residualInertia_eq_one_of_unipotent y ht g (unipotent y t ht g)) v

open AlgebraicGeometry in
/-- The integral curve formula when the actual residual local system has rank
at most one over a field of two elements. Descent identifies its cohomology,
and its positive inertia acts trivially at every puncture. -/
theorem CurveReduction.curveFormula_of_binaryLine [NeZero (2 : Alg k)]
    {U : Scheme.{0}} (j : U ⟶ binaryProjectiveLine (Alg k)) [IsOpenImmersion j] [IrreducibleSpace U]
    (boundary : P ≃ punctures (Alg k) j) (two : Nat.card (κ) = 2) (line : finrank Q.R Q.V ≤ 1)
    (x : GeometricPoint U) (F : Sheaf U.smallEtaleTopology (ModuleCat.{0} (κ)))
    (lisse : ftlcProperty U (κ) (liftedResidualSystem F))
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank Q.R Q.V)
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      (fourierCompactModuleFunctor j (κ) d.val).obj F))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L := by
  let N := ModuleCat.of (κ) ((κ) ⊗[Q.R] Q.V)
  have size : finrank (κ) N = finrank Q.R Q.V := Module.finrank_baseChange
  obtain ⟨e⟩ := binaryLine_smallSystem_constant two (puncturedLine_unibranch (Alg k) j)
    x F lisse N (rank.trans size.symm) (size.le.trans line)
  apply Q.curveFormula_of_constant j boundary _ _ off
  · intro y t _ g v
    exact LinearMap.congr_fun (binaryLineAction_eq_one two (size.le.trans line)
      (extendLattice (κ) Q.ρ) g.val) v
  · intro d
    exact ⟨(low d).some.trans ((fourierCompactModuleFunctor j (κ) d.val).mapIso e).toLinearEquiv⟩

/-- Integral models for the actual curve systems and finite-coefficient
Euler–Poincaré on their reduced compact complexes. -/
def IntegralCurveModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ Q : CurveReduction E L, Q.ResidueFormula

theorem curveFormula_of_integralModels (models : IntegralCurveModels E) (L : E.curveSystem k P)
    (odd : ringChar k ≠ 2) : CurveFormula E L := by
  obtain ⟨Q,residual⟩ := models k P L odd
  exact Q.curveFormula residual

end DimensionGrowth.Fourier
