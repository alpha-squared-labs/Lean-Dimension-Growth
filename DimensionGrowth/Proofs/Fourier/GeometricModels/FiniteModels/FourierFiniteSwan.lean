/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierWildLattice
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierArtinSchreierCurve
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticValuationWild
import all DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticTwistedWildStalk
import all DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzTameInertia
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RepresentationTheory.Stabilizer
import TauCeti.Algebra.GroupWithZero.Range

/-! At a chosen prolongation restriction sends positive upper inertia
into its finite-level group. This bounds the absolute Swan integral
even before identifying the precise image of restriction. -/

@[expose] public noncomputable section
open Module MeasureTheory
open scoped Classical ENNReal WithZero
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity TauCeti.IsLocalRing

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
variable {S V W : Type} [Field S] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module S W]

/-- Upper-numbering integral on the chosen geometric generic group
for any coefficient field, including finite coefficients. -/
def coefficientSwan (O : ValuationSubring Ω) (ρ : Representation S (Gal(Ω/F)) V) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, (Set.Ioi (0 : ℝ)).indicator (fun u ↦ (inertiaFixedCodim ρ (upperAt F O u) : ℝ≥0∞)) t

theorem upperAt_map_le (O : ValuationSubring Ω) (D : FiniteGaloisIntermediateField F Ω)
    (w : Valuation D ℤᵐ⁰) (place : O.comap (algebraMap D Ω) = w.valuationSubring) (t : ℝ) :
    (upperAt F O t).map (AlgEquiv.restrictNormalHom D) ≤ upperGroup F w t := by
  apply Subgroup.map_le_iff_le_comap.mpr
  intro g hg
  let P := O.comap (algebraMap D Ω)
  have atD := Subgroup.mem_iInf.mp hg D
  change AlgEquiv.restrictNormalHom D.toIntermediateField g ∈
    (upperRamificationGroup (P.decompositionSubgroup F) P t).map (P.decompositionSubgroup F).subtype at atD
  have eq : P = w.valuationSubring := place
  rw [eq] at atD
  exact atD

private theorem codim_mono {G : Type} [Group G] (ρ : Representation S G W)
    [FiniteDimensional S W] {A B : Subgroup G} (le : A ≤ B) :
    inertiaFixedCodim ρ A ≤ inertiaFixedCodim ρ B := by
  have inc : Representation.invariants (ρ.comp B.subtype) ≤ Representation.invariants (ρ.comp A.subtype) :=
    fun _ h g ↦ h ⟨g.val,le g.property⟩
  exact Nat.sub_le_sub_left (Submodule.finrank_mono inc) _

/-- Additivity of the upper-numbering Swan integral over the original
coefficient field, including finite residue fields. Only the middle
term must factor through finite groups of invertible order on positive
inertia. -/
theorem coefficientSwan_exact {U : Type} [AddCommGroup U] [Module S U]
    [FiniteDimensional S U] [FiniteDimensional S V] [FiniteDimensional S W]
    (O : ValuationSubring Ω) (ρ : Representation S (Gal(Ω/F)) U)
    (σ : Representation S (Gal(Ω/F)) V) (τ : Representation S (Gal(Ω/F)) W)
    (f : U →ₗ[S] V) (g : V →ₗ[S] W) (ef : ∀ h a, f (ρ h a) = σ h (f a))
    (eg : ∀ h a, g (σ h a) = τ h (g a)) (inj : Function.Injective f) (ex : Function.Exact f g)
    (onto : Function.Surjective g)
    (finite : ∀ t : ℝ, 0 < t → Nonempty (InertiaQuotient σ (upperAt F O t))) :
    coefficientSwan O σ = coefficientSwan O ρ + coefficientSwan O τ := by
  let I := upperAt F O
  let c := fun {M : Type} [AddCommGroup M] [Module S M] (a : Representation S (Gal(Ω/F)) M) ↦
    (Set.Ioi (0 : ℝ)).indicator fun t ↦ (inertiaFixedCodim a (I t) : ℝ≥0∞)
  have measurable : Measurable (c ρ) := by
    apply Measurable.indicator _ measurableSet_Ioi
    apply Antitone.measurable
    intro t u h
    apply Nat.cast_le.mpr
    exact codim_mono ρ (iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono (upperRamificationGroup_antitone _ _ h)))
  change (∫⁻ t : ℝ, c σ t) = (∫⁻ t : ℝ, c ρ t) + ∫⁻ t : ℝ, c τ t
  rw [← lintegral_add_left measurable]
  apply lintegral_congr
  intro t
  by_cases h : 0 < t
  · simp only [c, Set.indicator_of_mem (Set.mem_Ioi.mpr h),
      inertiaFixedCodim_exact_of_unitQuotient ρ σ τ f g ef eg inj ex onto (I t) (finite t h).some,Nat.cast_add]
  · simp [c,Set.indicator_of_notMem (fun ht ↦ h (Set.mem_Ioi.mp ht))]

theorem coefficientSwan_le_quotient (O : ValuationSubring Ω) (D : FiniteGaloisIntermediateField F Ω)
    (w : Valuation D ℤᵐ⁰) (place : O.comap (algebraMap D Ω) = w.valuationSubring) [FiniteDimensional S W]
    {ρ : Representation S (Gal(Ω/F)) V} (τ : Representation S (Gal(D/F)) W)
    (e : ρ.Equiv (τ.comp (AlgEquiv.restrictNormalHom D))) :
    coefficientSwan O ρ ≤ quotientUpperSwan F w τ := by
  apply lintegral_mono
  intro t
  by_cases pos : 0 < t
  · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr pos),inertiaFixedCodim_quotient τ _ e,Nat.cast_le]
    exact codim_mono τ (upperAt_map_le O D w place t)
  · simp only [Set.indicator_of_notMem (fun h ↦ pos (Set.mem_Ioi.mp h)),le_refl]

private theorem codim_bot {G : Type} [Group G] (ρ : Representation S G W) :
    inertiaFixedCodim ρ ⊥ = 0 := by
  have fixed : Representation.invariants (ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
    apply top_unique
    intro v _ g
    change ρ (g : G) v = v
    rw [show (g : G) = 1 from g.property,map_one]
    rfl
  rw [inertiaFixedCodim,fixed,finrank_top,Nat.sub_self]

/-- A normalized discrete place at a finite Galois level has finite
Swan integral in every characteristic of the coefficient field. -/
theorem quotientUpperSwan_lt_top {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L]
    (w : Valuation L ℤᵐ⁰) (normalized : Function.Surjective w) (τ : Representation S (Gal(L/F)) W) :
    quotientUpperSwan F w τ < ⊤ := by
  let A := w.valuationSubring
  let G := A.decompositionSubgroup F
  have : Nontrivial w.valueGroup := w.nontrivial_valueGroup_of_surjective normalized
  have : IsDiscreteValuationRing A := w.valuationSubring_isDiscreteValuationRing
  have : FaithfulSMul G A := faithful_decomposition A
  obtain ⟨m,tail⟩ := exists_forall_upperRamificationGroup_eq_bot (w.valuationSubring.decompositionSubgroup F) w.valuationSubring
  apply lt_of_le_of_lt (b := ∫⁻ t : ℝ, (Set.Ioc (0 : ℝ) m).indicator (fun _ ↦ (finrank S W : ℝ≥0∞)) t)
  · apply lintegral_mono
    intro t
    by_cases pos : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr pos)]
      by_cases low : t ≤ m
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨pos,low⟩)]
        exact_mod_cast Nat.sub_le _ _
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc 0 m ↦ low h.2),upperGroup,tail t (le_of_not_ge low),
          Subgroup.map_bot,codim_bot]
        simp
    · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioi (0:ℝ) ↦ pos h)]
      exact zero_le
  · rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

/-- A representation on a finite set of vectors with open stabilizers
factors through one finite Galois subextension of the original field. -/
theorem finiteMonodromy_of_openStabilizers [IsGalois F Ω] [Finite V]
    (ρ : Representation S (Gal(Ω/F)) V) (lisse : ∀ v, IsOpen {g | ρ g v = v}) :
    ∃ (D : FiniteGaloisIntermediateField F Ω) (τ : Representation S (Gal(D/F)) V),
      τ.comp (AlgEquiv.restrictNormalHom D) = ρ := by
  have openKer : IsOpen (ρ.ker : Set (Gal(Ω/F))) := by
    have eq : (ρ.ker : Set (Gal(Ω/F))) = ⋂ v, {g | ρ g v = v} := by
      ext g
      change ρ g = 1 ↔ _
      rw [LinearMap.ext_iff,Set.mem_iInter]
      rfl
    rw [eq]
    exact isOpen_iInter_of_finite lisse
  obtain ⟨D,hD⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp
    (openKer.mem_nhds ρ.ker.one_mem)
  let f : Gal(Ω/F) →* Gal(D/F) := AlgEquiv.restrictNormalHom D
  have ker : f.ker ≤ ρ.ker := by
    change (AlgEquiv.restrictNormalHom D.toIntermediateField).ker ≤ ρ.ker
    rw [IntermediateField.restrictNormalHom_ker]
    exact hD
  let e := QuotientGroup.quotientKerEquivOfSurjective f (AlgEquiv.restrictNormalHom_surjective _)
  let τ := (QuotientGroup.lift f.ker ρ ker).comp e.symm.toMonoidHom
  refine ⟨D,τ,MonoidHom.ext fun g ↦ ?_⟩
  change QuotientGroup.lift f.ker ρ ker (e.symm (f g)) = ρ g
  rw [← show e (QuotientGroup.mk g) = f g from rfl,e.symm_apply_apply]
  rfl

open scoped MatrixGroups TensorProduct in
/-- Continuity on the underlying finite free binary lattice implies
open stabilizers on the reduction over any field of characteristic two.
The coefficient ring of the lattice can be ramified over the binary integers. -/
theorem openStabilizers_binaryReduction {R K G M : Type} [CommRing R] [Algebra ℤ_[2] R]
    [Field K] [CharP K 2] [Algebra R K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [Module R M] [Module ℤ_[2] M] [IsScalarTower ℤ_[2] R M]
    {d : ℕ} (b : Basis (Fin d) ℤ_[2] M) (ρ : Representation R G M)
    (cont : Continuous (latticeMatrices b ρ)) :
    ∀ x, IsOpen {g | extendLattice K ρ g x = x} := by
  let f := PadicInt.toZModPow (p := 2) 1
  let red := (Matrix.GeneralLinearGroup.map (n := Fin d) f).comp (latticeMatrices b ρ)
  have cf : Continuous (Matrix.GeneralLinearGroup.map (n := Fin d) f) :=
    Continuous.units_map _ (continuous_id.matrix_map (Katz.reduction_continuous _))
  have op : IsOpen (red.ker : Set G) :=
    (isOpen_discrete ({1} : Set (GL (Fin d) (ZMod (2^1))))).preimage (cf.comp cont)
  have ker : red.ker ≤ (extendLattice K ρ).ker := by
    intro g hg
    let E := LinearMap.toMatrixAlgEquiv b
    let X := E (restrictBinary ρ g)
    have zero : f.mapMatrix (X-1) = 0 := by
      rw [map_sub,map_one,sub_eq_zero]
      exact congrArg Units.val (show red g = 1 from hg)
    have div (i j : Fin d) : (2 : ℤ_[2]) ∣ (X-1) i j := by
      rw [← Ideal.mem_span_singleton]
      have hz : (X-1) i j ∈ RingHom.ker f := congrArg (fun A : Matrix (Fin d) (Fin d) (ZMod (2^1)) ↦ A i j) zero
      simpa only [f,PadicInt.ker_toZModPow,pow_one,Nat.cast_ofNat] using hz
    choose N eq using div
    have difference : restrictBinary ρ g - 1 = (2 : ℤ_[2]) • E.symm (Matrix.of N) := by
      apply E.injective
      rw [map_sub,map_one,map_smul,E.apply_symm_apply]
      exact Matrix.ext eq
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    change a ⊗ₜ[R] (ρ g v) = a ⊗ₜ[R] v
    have dv : ρ g v - v = (2 : ℤ_[2]) • (E.symm (Matrix.of N) v) := LinearMap.congr_fun difference v
    rw [← sub_eq_zero,← TensorProduct.tmul_sub,dv,two_smul,TensorProduct.tmul_add,
      ← TensorProduct.add_tmul,← two_mul,show (2 : K) = 0 from CharP.cast_eq_zero K 2,zero_mul,TensorProduct.zero_tmul]
  intro x
  apply Subgroup.isOpen_mono (H₂ := (extendLattice K ρ).stabilizer x) _ op
  intro g hg
  exact LinearMap.congr_fun (ker hg) x

/-- One finite Galois quotient realizes the entire residual system of a
continuous integral lattice, at every puncture simultaneously. -/
theorem finiteMonodromy_binaryReduction [IsGalois F Ω] {R K M : Type} [CommRing R] [Algebra ℤ_[2] R]
    [Field K] [Finite K] [CharP K 2] [Algebra R K] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module ℤ_[2] M] [IsScalarTower ℤ_[2] R M] {d : ℕ} (b : Basis (Fin d) ℤ_[2] M)
    (ρ : Representation R (Gal(Ω/F)) M) (cont : Continuous (latticeMatrices b ρ)) :
    ∃ (D : FiniteGaloisIntermediateField F Ω) (τ : Representation K (Gal(D/F)) (TensorProduct R K M)),
      τ.comp (AlgEquiv.restrictNormalHom D) = extendLattice K ρ := by
  have : Finite (TensorProduct R K M) := Finite.of_injective
    (finBasis K (TensorProduct R K M)).equivFun (LinearEquiv.injective _)
  exact finiteMonodromy_of_openStabilizers _ (openStabilizers_binaryReduction b ρ cont)

/-- The absolute Swan integral of a finite lisse representation at any
geometric discrete place is finite. -/
theorem coefficientSwan_lt_top_of_openStabilizers [IsGalois F Ω] [Finite V] [FiniteDimensional S V]
    (ρ : Representation S (Gal(Ω/F)) V) (lisse : ∀ v, IsOpen {g | ρ g v = v})
    (v : Valuation F ℤᵐ⁰) (normalized : Function.Surjective v) (O : ValuationSubring Ω)
    (above : O.comap (algebraMap F Ω) = v.valuationSubring) : coefficientSwan O ρ < ⊤ := by
  obtain ⟨D,τ,factor⟩ := finiteMonodromy_of_openStabilizers ρ lisse
  obtain ⟨w,nw,place⟩ := normalizeAt v normalized (O.comap (algebraMap D Ω)) (levelAbove O D v above)
  rw [← factor]
  exact (coefficientSwan_le_quotient O D w place.symm τ (Representation.Equiv.refl _)).trans_lt
    (quotientUpperSwan_lt_top w nw τ)

/-- The absolute characteristic-zero Swan conductor of a continuous
integral lattice is finite at every normalized discrete place of a
geometric curve in odd characteristic. -/
theorem upperSwan_binaryLattice_lt_top {K R M : Type} [Field K] {p d : ℕ} [Fact p.Prime] [CharP K p]
    (odd : p ≠ 2) [CommRing R] [IsLocalRing R] [Algebra ℤ_[2] R] [Finite (IsLocalRing.ResidueField R)]
    [CharP (IsLocalRing.ResidueField R) 2] [Algebra R Coeff] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Module ℤ_[2] M] [IsScalarTower ℤ_[2] R M]
    (b : Basis (Fin d) ℤ_[2] M) (ρ : Representation R (GeometricGroup K) M)
    (cont : Continuous (latticeMatrices b ρ)) (v : Valuation (RatFunc K) ℤᵐ⁰) (nv : Function.Surjective v)
    (O : ValuationSubring (GenericPoint K)) (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    upperSwan O (extendLattice Coeff ρ) < ⊤ := by
  let κ := IsLocalRing.ResidueField R
  have : Finite (TensorProduct R κ M) := Finite.of_injective (finBasis κ (TensorProduct R κ M)).equivFun
    (LinearEquiv.injective _)
  rw [upperSwan_binaryLattice odd b ρ cont v nv O above]
  exact coefficientSwan_lt_top_of_openStabilizers _ (openStabilizers_binaryReduction b ρ cont) v nv O above

/-- On a prolongation of infinity, a nontrivial Artin–Schreier
character with a polynomial pole of degree prime to p has absolute
Swan integral at most that degree, computed on its cyclic quotient. -/
theorem polynomialCharacterSwan_le_degree {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    {p : ℕ} [hpp : Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) (pos : 0 < P.natDegree)
    (cop : p.Coprime P.natDegree) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (KloostermanPolynomialCover.value P)) :
    ∃ O : ValuationSubring (GenericPoint K),
      O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (KloostermanPolynomialCover.infinity K).valuationSubring ∧
      coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root)) ≤ P.natDegree := by
  let F := RatFunc K
  let Ω := GenericPoint K
  obtain ⟨L,normal,χ,nχ,_,factor,degree,w,_,above,_,groups,_⟩ :=
    polynomial_character_pole (p := p) ψ nt P pos cop root
  let : Normal F L := normal
  let : FiniteDimensional F L := Module.finite_of_finrank_pos (degree.symm ▸ hpp.out.pos)
  let : IsGalois F L := {}
  let D : FiniteGaloisIntermediateField F Ω := ⟨L⟩
  obtain ⟨O,place⟩ := existsProlongation (E := Ω) w.valuationSubring
  refine ⟨O,?_,?_⟩
  · change O.comap (algebraMap F Ω) = _
    rw [IsScalarTower.algebraMap_eq F L Ω,← ValuationSubring.comap_comap,place]
    exact (Valuation.isEquiv_iff_valuationSubring ..).mp above
  · rw [factor]
    exact (coefficientSwan_le_quotient O D w place (characterLine χ) (Representation.Equiv.refl _)).trans_eq
      (quotientUpperSwan_singleBreak w χ nχ P.natDegree groups)

end DimensionGrowth.Fourier
