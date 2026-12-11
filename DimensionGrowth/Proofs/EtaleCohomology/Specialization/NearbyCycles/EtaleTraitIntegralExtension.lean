/-
Portions copyright (c) 2026 The Tau Ceti contributors.
Released under Apache 2.0 license as described in the Tau Ceti LICENSE file.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierStrictTrait
public import TauCeti.RingTheory.Henselian.Radical
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.AdjoinRoot.Idempotent
import TauCeti.RingTheory.Henselian.Idempotent
import TauCeti.RingTheory.Idempotents.Polynomial
import TauCeti.RingTheory.Ideal.GoingUp

/-! Integral extensions of the henselian trait in SGA 7 I, Exp. I, 4.2(ii).
The idempotent argument is adapted from Tau Ceti, RingTheory/Henselian/Integral
(Stacks 09XI, 09XK and 04GH). We use the residue-point lifting on this project's
étale site to lift the two factors of a monic polynomial. -/

@[expose] public noncomputable section
open Polynomial IsLocalRing
namespace DimensionGrowth.EtaleNearbyCycles

private theorem henselFactors {R : Type*} [CommRing R] [HenselianLocalRing R]
    {p : Polynomial R} (hp : p.Monic) {g₀ h₀ : Polynomial (ResidueField R)}
    (hg₀ : g₀.Monic) (hh₀ : h₀.Monic) (cop : IsCoprime g₀ h₀)
    (prod : p.map (residue R) = g₀ * h₀) :
    ∃ g h : Polynomial R, g.Monic ∧ h.Monic ∧ g * h = p ∧ IsCoprime g h ∧
      g.map (residue R) = g₀ ∧ h.map (residue R) = h₀ := by
  let m := g₀.natDegree
  let k := h₀.natDegree
  have deg : p.natDegree = m + k := by
    rw [← hp.natDegree_map (residue R),prod,hg₀.natDegree_mul hh₀]
  let P : MonicDegreeEq R p.natDegree := .mk p hp rfl
  let B := UniversalCoprimeFactorizationRing m k deg P
  let ψ : B →ₐ[R] ResidueField R := (UniversalCoprimeFactorizationRing.homEquiv _ m k deg P).symm
    ⟨(.mk g₀ hg₀ rfl,.mk h₀ hh₀ rfl),prod.symm,cop⟩
  have atResidue : (UniversalCoprimeFactorizationRing.homEquiv (ResidueField R) m k deg P) ψ =
      ⟨(.mk g₀ hg₀ rfl,.mk h₀ hh₀ rfl),prod.symm,cop⟩ :=
    (UniversalCoprimeFactorizationRing.homEquiv (ResidueField R) m k deg P).apply_symm_apply _
  obtain ⟨φ,hφ,_⟩ := EtaleCompactSections.HenselianPoint.existsUnique_algHom_comp_eq ψ
  let fac := UniversalCoprimeFactorizationRing.homEquiv R m k deg P φ
  refine ⟨fac.val.1.val,fac.val.2.val,fac.val.1.monic,fac.val.2.monic,
    by simpa [P] using fac.property.1,fac.property.2,?_,?_⟩
  · have eq := UniversalCoprimeFactorizationRing.homEquiv_comp_fst R m k deg P φ (Algebra.ofId R (ResidueField R))
    rw [hφ,atResidue] at eq
    exact (congrArg Subtype.val eq).symm
  · have eq := UniversalCoprimeFactorizationRing.homEquiv_comp_snd R m k deg P φ (Algebra.ofId R (ResidueField R))
    rw [hφ,atResidue] at eq
    exact (congrArg Subtype.val eq).symm

open TauCeti in
private theorem henselianRing_of_forall_exists_isIdempotentElem_adjoinRoot {R : Type*} [CommRing R] {I : Ideal R}
    (hjac : I ≤ Ring.jacobson R)
    (H : ∀ f : R[X], f.Monic → ∀ s : AdjoinRoot f,
      s * s - s ∈ I.map (algebraMap R (AdjoinRoot f)) →
      ∃ e : AdjoinRoot f, IsIdempotentElem e ∧ e - s ∈ I.map (algebraMap R (AdjoinRoot f))) :
    HenselianRing R I where
  jac := hjac
  is_henselian f hf a₀ hfa₀ hunit := by
    set J := I.map (algebraMap R (AdjoinRoot f))
    obtain ⟨γ, hγ, hxγ, hrγ⟩ := exists_mul_self_sub_mem_of_isUnit_eval_derivative hfa₀ hunit
    -- The idempotent lift `e` of `γ` cuts out the factor `R[X]/(X - a₀)` of `R[X]/(f)`.
    obtain ⟨e, he, heγ⟩ := H f hf γ hγ
    refine hf.exists_isRoot_of_isIdempotentElem hjac he ?_ fun r hr ↦ hrγ r ?_
    · rw [← sub_add_cancel e γ, mul_add]
      exact add_mem (J.mul_mem_left _ heγ) hxγ
    · rw [← sub_sub_cancel e γ, smul_sub, Algebra.smul_def r (e - γ)]
      exact sub_mem hr (J.mul_mem_left _ heγ)


open Ideal in
private theorem exists_isIdempotentElem_sub_mem_map_of_isIntegral {R S : Type*} [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] {s : S}
    (hs : s * s - s ∈ (maximalIdeal R).map (algebraMap R S)) :
    ∃ e : S, IsIdempotentElem e ∧ e - s ∈ (maximalIdeal R).map (algebraMap R S) := by
  -- `s * s - s` is integral over `I`: it is a root of a monic `q ≡ Xᵈ` modulo `I`.
  obtain ⟨q, hq, hqs, hqI⟩ := Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map hs
  set d := q.natDegree
  have hqmap : q.map (residue R) = X ^ d :=
    (IsDistinguishedAt.mk ⟨fun h ↦ hqI _ h.ne⟩ hq).map_eq_X_pow
  -- So `s` is a root of the monic `P = q(X² - X) (X² - X) ≡ Xᵈ⁺¹ (X - 1)ᵈ⁺¹` modulo `I`.
  set Q : R[X] := X * (X - C 1)
  have hQ : Q.Monic := monic_X.mul (monic_X_sub_C 1)
  have hQdeg : Q.natDegree ≠ 0 := by
    rw [monic_X.natDegree_mul (monic_X_sub_C 1), natDegree_X]
    omega
  set P := q.comp Q * Q
  have hP : P.Monic := (hq.comp hQ hQdeg).mul hQ
  have hPs : aeval s P = 0 := by
    have : aeval s Q = s * s - s := by simp [Q]; ring
    rw [aeval_mul, aeval_comp, this, hqs, zero_mul]
  have hPmap : P.map (residue R) = X ^ (d + 1) * (X - C 1) ^ (d + 1) := by
    have hQmap : Q.map (residue R) = X * (X - C 1) := by simp [Q]
    rw [Polynomial.map_mul, map_comp, hqmap, X_pow_comp, ← pow_succ, hQmap, mul_pow]
  have hcop : IsCoprime (X ^ (d + 1) : (ResidueField R)[X]) ((X - C 1) ^ (d + 1)) :=
    IsCoprime.pow ⟨1, -1, by rw [map_one]; ring⟩
  obtain ⟨g, h, -, -, hgh, ⟨a, b, hab⟩, hgmap, hhmap⟩ :=
    henselFactors hP (monic_X_pow _) ((monic_X_sub_C _).pow _) hcop hPmap
  refine ⟨aeval s (a * g), ?_, aeval_mul_sub_mem_map_of_add_eq_one (maximalIdeal R) hs hab hgmap hhmap⟩
  -- `a(s) g(s)` and `b(s) h(s)` are complementary idempotents, since `g h = P` kills `s`.
  have h1 : aeval s (a * g) + aeval s (b * h) = 1 := by rw [← map_add, hab, map_one]
  have hagbh : a * g * (b * h) = a * b * P := by rw [← hgh]; ring
  have h0 : aeval s (a * g) * aeval s (b * h) = 0 := by
    rw [← map_mul, hagbh, map_mul, hPs, mul_zero]
  exact (IsIdempotentElem.of_mul_add h0 h1).1


theorem henselianMappedIdeal (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] :
    HenselianRing S ((maximalIdeal R).map (algebraMap R S)) :=
  henselianRing_of_forall_exists_isIdempotentElem_adjoinRoot
    (Ideal.map_le_ringJacobson_of_isIntegral HenselianRing.jac)
    fun f hf s hs ↦ by
      have : Module.Finite S (AdjoinRoot f) := hf.finite_adjoinRoot
      have : Algebra.IsIntegral R (AdjoinRoot f) := Algebra.IsIntegral.trans S
      rw [Ideal.map_map,← IsScalarTower.algebraMap_eq] at hs ⊢
      exact exists_isIdempotentElem_sub_mem_map_of_isIntegral hs

/-- A nontrivial connected finite algebra over a henselian local ring is local henselian. -/
theorem henselianFiniteConnected (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [Nontrivial S] [Algebra R S] [Module.Finite R S]
    (connected : ∀ e : S, IsIdempotentElem e → e = 0 ∨ e = 1) : HenselianLocalRing S := by
  let J := (maximalIdeal R).map (algebraMap R S)
  have hensel : HenselianRing S J := henselianMappedIdeal R S
  have : IsArtinianRing (S ⧸ J) := by
    let := Ideal.Quotient.field (maximalIdeal R)
    have : Module.Finite (R ⧸ maximalIdeal R) (S ⧸ J) := .of_restrictScalars_finite R _ _
    exact IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _
  have : IsLocalRing S := TauCeti.HenselianRing.isLocalRing_of_forall_isIdempotentElem J connected
  have radical : HenselianRing S J.radical := inferInstance
  rw [show J.radical = maximalIdeal S from TauCeti.radical_map_maximalIdeal_of_isIntegral] at radical
  exact TauCeti.HenselianRing.henselianLocalRing S

/-- A finite domain over a henselian local ring is a henselian local ring. -/
theorem henselianFiniteDomain (R S : Type*) [CommRing R] [HenselianLocalRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] : HenselianLocalRing S :=
  henselianFiniteConnected R S fun _ h ↦ IsIdempotentElem.iff_eq_zero_or_one.mp h

/-- The integral closure of a strictly henselian DVR in any finite separable
extension of its generic field is again a strictly henselian DVR. -/
theorem strictTrait_finiteSeparableNormalization (A K L : Type) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    let B := integralClosure A L
    ∃ (_ : HenselianLocalRing B) (_ : IsDiscreteValuationRing B),
      IsSepClosed (ResidueField B) ∧ IsFractionRing B L := by
  let B := integralClosure A L
  have : Module.Finite A B := IsIntegralClosure.finite A K L B
  have h : HenselianLocalRing B := henselianFiniteDomain A B
  have ded : IsDedekindDomain B := integralClosure.isDedekindDomain A K L
  have inj : Function.Injective (algebraMap A L) :=
    IsScalarTower.algebraMap_eq A K L ▸ (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have injB : Function.Injective (algebraMap A B) := fun a b e ↦ inj (congrArg Subtype.val e)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr injB
  have nf : ¬ IsField B := fun field ↦ IsDiscreteValuationRing.not_isField A
    (isField_of_isIntegral_of_isField injB field)
  have dv : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B nf).out 3 1).mp ded
  have : Algebra.IsIntegral A (ResidueField B) := Algebra.IsIntegral.trans B
  have : Algebra.IsIntegral (ResidueField A) (ResidueField B) := Algebra.IsIntegral.tower_top A
  exact ⟨h,dv,Algebra.IsAlgebraic.isSepClosed (F := ResidueField A),
    IsIntegralClosure.isFractionRing_of_finite_extension A K L B⟩

end DimensionGrowth.EtaleNearbyCycles
