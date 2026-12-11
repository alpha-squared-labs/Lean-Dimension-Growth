/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveResidualExact
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Stabilizer
import all DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierFilteredCurve

/-! The finite-coefficient curve test on a fixed punctured line is
determined by its irreducible continuous generic representations. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped WithZero
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity EtaleCompactSections Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

private theorem representationKernel_open {S G W : Type} [Field S] [Group G] [TopologicalSpace G]
    [AddCommGroup W] [Module S W] [Finite W] (ρ : Representation S G W)
    (op : ∀ v, IsOpen {g | ρ g v = v}) : IsOpen (ρ.ker : Set G) := by
  have eq : (ρ.ker : Set G) = ⋂ v, {g | ρ g v = v} := by
    ext g
    change ρ g = 1 ↔ _
    rw [LinearMap.ext_iff,Set.mem_iInter]
    rfl
  rw [eq]
  exact isOpen_iInter_of_finite op

variable {S K W : Type} [Field S] [Finite S] [CharP S 2] [Field K] [AddCommGroup W] [Module S W]
    {p : ℕ} [Fact p.Prime] [CharP K p] {U : Scheme.{0}} [IrreducibleSpace U]
    {j : U ⟶ binaryProjectiveLine K} [IsOpenImmersion j]
    {ρ : Representation S (GeometricGroup K) W}

omit [Finite S] in
/-- For any finite continuous residual representation, each positive
upper inertia image above a normalized puncture has odd order. -/
theorem residualCurve_inertiaQuotient [Finite W] (odd : p ≠ 2)
    (op : ∀ v, IsOpen {g | ρ g v = v})
    (v : Valuation (RatFunc K) ℤᵐ⁰) (nv : Function.Surjective v)
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring)
    {t : ℝ} (ht : 0 < t) : Nonempty (InertiaQuotient ρ (upperAt (RatFunc K) O t)) := by
  let I := upperAt (RatFunc K) O t
  let π := ρ.asGroupHom.comp I.subtype
  have ker : (π.ker : Set I) = Subtype.val ⁻¹' (ρ.ker : Set (GeometricGroup K)) := by
    ext g
    exact ⟨fun h ↦ congrArg Units.val h,fun h ↦ Units.ext h⟩
  have : CharP (IsLocalRing.ResidueField S) 2 :=
    charP_of_injective_algebraMap (IsLocalRing.residue S).injective 2
  have : Finite (Module.End S W) :=
    Finite.of_injective (fun f : Module.End S W ↦ (f : W → W)) DFunLike.coe_injective
  have : Finite (Module.End S W)ˣ := Finite.of_injective Units.val Units.val_injective
  exact inertiaQuotient_of_openKernel ρ I odd (upperAt_proP v nv O above ht) π
    (ker ▸ (representationKernel_open ρ op).preimage continuous_subtypeVal)
    (Units.coeHom (Module.End S W)) (fun _ ↦ rfl)

variable [IsAlgClosed K] [NeZero (2 : K)] [Fintype (punctures K j)]

/-- Both the compact groups and the Euler formula are known for
trivial generic monodromy over any finite binary coefficient field. -/
theorem GenericCurveLocalSystem.eulerPoincare_trivial [FiniteDimensional S W]
    (A : GenericCurveLocalSystem K j ρ) (trivial : ∀ g, ρ g = 1)
    (O : punctures K j → ValuationSubring (GenericPoint K)) :
    (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj A.F)) ∧ A.eulerPoincare O := by
  let x := curveGeometricGenericPoint K j
  let act := residualFibreAction (U := U) A.F A.lisse x
  have image : IsPGroup 2 act.range := by
    rintro ⟨_,h,rfl⟩
    refine ⟨0,Subtype.ext ?_⟩
    obtain ⟨g,rfl⟩ := curveGenericMonodromy_surjective K j h
    simp only [pow_zero,pow_one,OneMemClass.coe_one]
    apply Equiv.ext
    intro y
    obtain ⟨w,rfl⟩ := A.fibre.surjective y
    exact (A.equivariant g w).symm.trans (by rw [trivial]; rfl)
  obtain ⟨n,hf⟩ := binaryFiltration_of_twoPrimary (U := U) A.F A.lisse x image
  have fin := (filteredCurveEuler K j n _ hf).1
  have groups (d : ℕ) (hd : d ≤ 2) : Finite ((fourierCompactModuleFunctor j S d).obj A.F) :=
    @Finite.of_injective _ _ (fin d hd) _ (liftedCurveCompact j A.F d).injective
  let Φ := Scheme.pointSmallEtale x.hom
  let M := (Φ.sheafFiber (A := ModuleCat.{0} S)).obj A.F
  let e : M ≃ W := (residualCoverStalkEquiv (U := U) A.F A.lisse x).trans A.fibre.symm
  have : Finite W := Module.finite_of_finite S
  have : Finite M := Finite.of_equiv W e.symm
  have size := binaryLength_congr e
  rw [binaryLength_module S M, binaryLength_module S W] at size
  have rank : finrank S M = finrank S W := by exact_mod_cast mul_right_cancel₀ (binaryLength_field_pos S).ne' size
  have h := filteredModuleCurveEuler K j A.F Φ hf
  change A.compactEuler = (finrank S M : ℤ) * (2 - Nat.card (punctures K j)) at h
  rw [rank] at h
  have conductor (x : punctures K j) : coefficientSwan (O x) ρ = 0 := by
    have fixed (I : Subgroup (GeometricGroup K)) : Representation.invariants (ρ.comp I.subtype) = ⊤ := by
      apply top_unique
      intro w _ g
      change ρ g.val w = w
      rw [trivial]
      rfl
    have codim (I : Subgroup (GeometricGroup K)) : inertiaFixedCodim ρ I = 0 := by
      rw [inertiaFixedCodim,fixed I,finrank_top,Nat.sub_self]
    simp [coefficientSwan,codim]
  refine ⟨groups,?_⟩
  unfold GenericCurveLocalSystem.eulerPoincare
  simp only [conductor, ENNReal.toReal_zero, Finset.sum_const_zero, sub_zero]
  exact_mod_cast h

/-- The generic representations reached by taking subrepresentations
and quotients of the given geometric generic fibre. -/
inductive GenericSubquotient (ρ : Representation S (GeometricGroup K) W) :
    {M : Type} → [AddCommGroup M] → [Module S M] → Representation S (GeometricGroup K) M → Prop
  | self : GenericSubquotient ρ ρ
  | sub {M : Type} [AddCommGroup M] [Module S M] {σ : Representation S (GeometricGroup K) M}
      (h : GenericSubquotient ρ σ) (N : Subrepresentation σ) : GenericSubquotient ρ N.toRepresentation
  | quotient {M : Type} [AddCommGroup M] [Module S M] {σ : Representation S (GeometricGroup K) M}
      (h : GenericSubquotient ρ σ) (N : Subrepresentation σ) : GenericSubquotient ρ N.quotient

/-- On a fixed punctured line it suffices to prove finiteness and the
Euler formula for nontrivial irreducible subquotients of the original
generic representation. All the intermediate sheaves descend on the same open. -/
theorem GenericCurveLocalSystem.eulerPoincare_of_irreducible [FiniteDimensional S W]
    (B : GenericCurveLocalSystem K j ρ) (odd : p ≠ 2)
    (v : punctures K j → Valuation (RatFunc K) ℤᵐ⁰) (normalized : ∀ x, Function.Surjective (v x))
    (O : punctures K j → ValuationSubring (GenericPoint K))
    (above : ∀ x, (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (v x).valuationSubring)
    (simple : ∀ {M : Type} [AddCommGroup M] [Module S M] [FiniteDimensional S M]
      (σ : Representation S (GeometricGroup K) M) (A : GenericCurveLocalSystem K j σ),
      GenericSubquotient ρ σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
      (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj A.F)) ∧ A.eulerPoincare O) :
    (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj B.F)) ∧ B.eulerPoincare O := by
  classical
  have : Finite W := Module.finite_of_finite S
  obtain ⟨unramified,op⟩ := (genericCurveLocalSystem_iff K j ρ).mp ⟨B⟩
  have openKer := representationKernel_open ρ op
  have descend {M : Type} [AddCommGroup M] [Module S M] [FiniteDimensional S M]
      (σ : Representation S (GeometricGroup K) M) (ker : ρ.ker ≤ σ.ker) :
      Nonempty (GenericCurveLocalSystem K j σ) := by
    have : Finite M := Module.finite_of_finite S
    apply (genericCurveLocalSystem_iff K j σ).mpr
    refine ⟨unramified.trans ker,fun x ↦ Subgroup.isOpen_mono (H₂ := σ.stabilizer x) ?_ openKer⟩
    intro g hg
    exact LinearMap.congr_fun (ker hg) x
  have inductionStep (n : ℕ) : ∀ {M : Type} [AddCommGroup M] [Module S M] [FiniteDimensional S M]
      (σ : Representation S (GeometricGroup K) M) (A : GenericCurveLocalSystem K j σ),
      ρ.ker ≤ σ.ker → GenericSubquotient ρ σ → finrank S M = n →
      (∀ d ≤ 2, Finite ((fourierCompactModuleFunctor j S d).obj A.F)) ∧ A.eulerPoincare O := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro M _ _ _ σ A factors occurs size
      by_cases triv : ∀ g, σ g = 1
      · exact A.eulerPoincare_trivial triv O
      have proper : Nontrivial (Subrepresentation σ) := by
        refine ⟨⊥,⊤,fun eq ↦ triv fun g ↦ LinearMap.ext fun x ↦ ?_⟩
        have zero : x = 0 := show x ∈ (⊥ : Subrepresentation σ) by rw [eq]; trivial
        simp [zero]
      by_cases irreducible : σ.IsIrreducible
      · exact simple σ A occurs irreducible (not_forall.mp triv)
      obtain ⟨N,nb,nt⟩ : ∃ N : Subrepresentation σ, N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! h
        exact irreducible { eq_bot_or_eq_top := fun N ↦ or_iff_not_imp_left.mpr (h N) }
      let L := N.toSubmodule
      have sub : ρ.ker ≤ N.toRepresentation.ker := by
        intro g hg
        apply LinearMap.ext
        intro x
        exact Subtype.ext (LinearMap.congr_fun (factors hg) x.val)
      have quot : ρ.ker ≤ N.quotient.ker := by
        intro g hg
        apply LinearMap.ext
        intro x
        obtain ⟨w,rfl⟩ := L.mkQ_surjective x
        exact congrArg L.mkQ (LinearMap.congr_fun (factors hg) w)
      have lower : ⊥ < L := bot_lt_iff_ne_bot.mpr fun e ↦ nb (Subrepresentation.toSubmodule_injective e)
      have upper : L < ⊤ := lt_top_iff_ne_top.mpr fun e ↦ nt (Subrepresentation.toSubmodule_injective e)
      have pos := Submodule.finrank_lt_finrank_of_lt lower
      have lt := Submodule.finrank_lt_finrank_of_lt upper
      rw [finrank_bot] at pos
      rw [finrank_top] at lt
      have total := L.finrank_quotient_add_finrank
      let A₁ := (descend N.toRepresentation sub).some
      let A₃ := (descend N.quotient quot).some
      obtain ⟨f₁,h₁⟩ := ih (finrank S L) (by omega) N.toRepresentation A₁ sub (occurs.sub N) rfl
      obtain ⟨f₃,h₃⟩ := ih (finrank S (M ⧸ L)) (by omega) N.quotient A₃ quot (occurs.quotient N) rfl
      have : Finite M := Module.finite_of_finite S
      have openStab := ((genericCurveLocalSystem_iff K j σ).mp ⟨A⟩).2
      exact A₁.eulerPoincare_exact A A₃ L.subtype L.mkQ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) Subtype.val_injective
        (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])) L.mkQ_surjective f₁ f₃ O
        (fun x _ ht ↦ residualCurve_inertiaQuotient odd openStab (v x) (normalized x) (O x) (above x) ht)
        (fun x ↦ coefficientSwan_lt_top_of_openStabilizers σ openStab (v x) (normalized x) (O x) (above x)) h₁ h₃
  exact inductionStep _ ρ B le_rfl .self rfl

section IntegralCurve
open scoped TensorProduct
attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
    {L : E.curveSystem k P} {Q : CurveReduction E L} (D : DescendedCurveCohomology Q)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "reduced" => extendLattice (κ) Q.ρ

/-- The remaining finite-coefficient tests for this individual curve
lattice, at the places of its own coordinate punctures. -/
def DescendedCurveCohomology.irreducibleTests : Prop :=
  letI := Fintype.ofEquiv P D.boundary
  ∀ {M : Type} [AddCommGroup M] [Module (κ) M] [FiniteDimensional (κ) M]
    (σ : Representation (κ) (GeometricGroup (Alg k)) M) (A : GenericCurveLocalSystem (Alg k) D.u σ),
    GenericSubquotient (reduced) σ → σ.IsIrreducible → (∃ g, σ g ≠ 1) →
    (∀ i ≤ 2, Finite ((fourierCompactModuleFunctor D.u (κ) i).obj A.F)) ∧
      A.eulerPoincare (Q.O ∘ D.boundary.symm)

/-- Finiteness and the curve formula for nontrivial irreducible
residual constituents imply the original integral formula. -/
theorem DescendedCurveCohomology.curveFormula_of_irreducible (odd : ringChar k ≠ 2)
    (tests : D.irreducibleTests) : CurveFormula E L := by
  let := Fintype.ofEquiv P D.boundary
  have : NeZero (2 : Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)⟩
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  have : CharP (Alg k) (ringChar k) := charP_of_injective_algebraMap (algebraMap k (Alg k)).injective _
  let A := Q.descendedSystem D.u D.unramified D.continuous
  apply Q.curveFormula (D.residueFormula_iff.mpr ?_)
  exact (A.eulerPoincare_of_irreducible odd
    (fun x ↦ FixedSquareEllipticOpen.parameterPlace (D.boundary.symm x).val)
    (fun x ↦ FixedSquareEllipticOpen.parameterPlace_surjective (D.boundary.symm x).val)
    (Q.O ∘ D.boundary.symm) (fun x ↦ D.above (D.boundary.symm x)) tests).2

/-- Integral models need the finite-coefficient test only on the
nontrivial irreducible constituents of their generic residual lattices. -/
def IntegralCurveIrreducibleModels (E : EtaleData) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2)) (L : E.curveSystem k P),
    ringChar k ≠ 2 → ∃ (Q : CurveReduction E L) (D : DescendedCurveCohomology Q),
      ¬IsPGroup 2 (extendLattice (IsLocalRing.ResidueField Q.R) Q.ρ).asGroupHom.range → D.irreducibleTests

theorem descentModels_of_irreducibleModels (models : IntegralCurveIrreducibleModels E) : IntegralCurveDescentModels E := by
  intro k _ _ P L odd
  obtain ⟨Q,D,test⟩ := models k P L odd
  exact ⟨Q,D,fun h ↦ D.residueFormula_iff.mp (Q.residueFormula_iff_curveFormula.mpr
    (D.curveFormula_of_irreducible odd (test h)))⟩
end IntegralCurve
end DimensionGrowth.Fourier
