/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.Divisors.CurveCompleteFibreContact
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! The simple and doubled moving points and the fixed branches have
pairwise distinct contractions to the original affine curve. Their order
bounds hold in the height-one localizations before deleting any fibres. -/

@[expose] public noncomputable section
open AlgebraicGeometry IsDedekindDomain Polynomial DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.CurveInterpolation

attribute [local instance] RingHom.ker_isPrime

private theorem dvrOrder_map_equiv {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (e : R ≃+* S) (a : R) (ha : a ≠ 0) : Ring.ord S (e a) = Ring.ord R a := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hi : Irreducible (e π) := hπ.map e.toMulEquiv
  rw [map_mul,map_pow,Ring.ord_mul_of_isUnit_left (u.isUnit.map e),
    Ring.ord_mul_of_isUnit_left u.isUnit,Ring.ord_pow (show e π ∈ nonZeroDivisors S by simpa using hi.ne_zero),
    Ring.ord_pow (show π ∈ nonZeroDivisors R by simpa using hπ.ne_zero),Ring.ord_of_irreducible hi,Ring.ord_of_irreducible hπ]

variable {k R : Type} [Field k] [IsAlgClosed k] [CommRing R] [IsDedekindDomain R]
  [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R] [Module.Finite k[X] R] [Module.IsTorsionFree k[X] R]

/-- A rational point on the original finite chart gives its height-one prime. -/
def affineEvaluationPrime (z : R →ₐ[k] k) : HeightOneSpectrum R := by
  let c := z (algebraMap k[X] R X)
  have inKer : algebraMap k[X] R (X - C c) ∈ RingHom.ker z := by
    change z (algebraMap k[X] R (X - C c)) = 0
    rw [map_sub,map_sub]
    change c - z (algebraMap k[X] R (algebraMap k k[X] c)) = 0
    rw [← IsScalarTower.algebraMap_apply,z.commutes]
    exact sub_self _
  refine ⟨RingHom.ker z,inferInstance,fun bot ↦ ?_⟩
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] R)).mpr (X_sub_C_ne_zero c)
    (Ideal.mem_bot.mp (bot ▸ inKer))

/-- The contracted marks remain distinct as points of the original curve. -/
theorem affineEvaluationPrime_injective : Function.Injective (affineEvaluationPrime (k := k) (R := R)) :=
  fun _ _ eq ↦ rationalPoint_kernel_injective (congrArg HeightOneSpectrum.asIdeal eq)

/-- A nonempty chart open supplies rational evaluations at all but
finitely many height-one primes of the original Dedekind domain. -/
theorem cofinite_contactChart_evaluations (f : k[X]) (V : (Spec (.of (localizedParameterChart R f))).Opens)
    (x₀ : localizedParameterChart R f →ₐ[k] k)
    (seed : Spec.map (CommRingCat.ofHom x₀.toRingHom) (IsLocalRing.closedPoint k) ∈ V) :
    ∃ bad : Finset (HeightOneSpectrum R), ∀ p ∉ bad, ∃ x : localizedParameterChart R f →ₐ[k] k,
      Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
        affineEvaluationPrime (x.comp (IsScalarTower.toAlgHom k R _)) = p := by
  classical
  let t := algebraMap k[X] R f
  let A := localizedParameterChart R f
  let π := PrimeSpectrum.comap (algebraMap R A)
  have emb := PrimeSpectrum.localization_away_isOpenEmbedding A t
  let U : Set (PrimeSpectrum R) := π '' V.1
  have op : IsOpen U := emb.isOpenMap _ V.isOpen
  let v₀ := Spec.map (CommRingCat.ofHom x₀.toRingHom) (IsLocalRing.closedPoint k)
  obtain ⟨_,⟨b,rfl⟩,hb,sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp op (π v₀) ⟨_,seed,rfl⟩
  have nb : b ≠ 0 := fun zero ↦ hb (zero ▸ (π v₀).asIdeal.zero_mem)
  have fin : {p : HeightOneSpectrum R | b ∈ p.asIdeal}.Finite := by
    simpa [Ideal.dvd_span_singleton] using (Ideal.finite_factors (I := Ideal.span {b}) (by simpa using nb))
  refine ⟨fin.toFinset,fun p hp ↦ ?_⟩
  have mem : (⟨p.asIdeal,p.isPrime⟩ : PrimeSpectrum R) ∈ PrimeSpectrum.basicOpen b := by simpa using hp
  obtain ⟨q,hq,eq⟩ := sub mem
  have ideals : q.asIdeal.comap (algebraMap R A) = p.asIdeal := congrArg PrimeSpectrum.asIdeal eq
  obtain ⟨z,hz⟩ := rationalEvaluationOfMaximal (k := k) p.asIdeal
  have unit : IsUnit (z t) := by
    apply isUnit_iff_ne_zero.mpr
    intro zero
    have inP : t ∈ p.asIdeal := hz ▸ (show t ∈ RingHom.ker z from zero)
    have inQ : t ∈ q.asIdeal.comap (algebraMap R A) := by rwa [ideals]
    exact q.isPrime.ne_top (q.asIdeal.eq_top_of_isUnit_mem inQ (IsLocalization.Away.algebraMap_isUnit t))
  let θ : A →+* k := IsLocalization.Away.lift t (g := z.toRingHom) unit
  have ev (a : R) : θ (algebraMap R A a) = z a := IsLocalization.Away.lift_eq t unit a
  let x : A →ₐ[k] k := { θ with commutes' := fun c ↦
    (congrArg θ (IsScalarTower.algebraMap_apply k R A c)).trans ((ev _).trans (z.commutes c)) }
  have res : x.comp (IsScalarTower.toAlgHom k R A) = z := AlgHom.ext ev
  have pt : affineEvaluationPrime (x.comp (IsScalarTower.toAlgHom k R A)) = p :=
    HeightOneSpectrum.ext (res ▸ hz)
  refine ⟨x,?_,pt⟩
  have same : Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) = q := by
    apply emb.injective
    apply Eq.trans _ eq.symm
    apply PrimeSpectrum.ext
    change ((IsLocalRing.maximalIdeal k).comap x.toRingHom).comap (algebraMap R A) = p.asIdeal
    rw [IsLocalRing.maximalIdeal_eq_bot]
    exact congrArg HeightOneSpectrum.asIdeal pt
  rwa [same]

private theorem chartOrder_at_contraction (f : k[X])
    (z : localizedParameterChart R f →ₐ[k] k) (g : R) (hg : g ≠ 0) :
    let A := localizedParameterChart R f
    let p := affineEvaluationPrime (z.comp (IsScalarTower.toAlgHom k R A))
    let Q := RingHom.ker z
    Ring.ord (Localization.AtPrime Q) (algebraMap A _ (algebraMap R A g)) =
      Ring.ord (Localization.AtPrime p.asIdeal) (algebraMap R _ g) := by
  let A := localizedParameterChart R f
  let q := RingHom.ker z
  let p := affineEvaluationPrime (z.comp (IsScalarTower.toAlgHom k R A))
  let L := Localization.AtPrime p.asIdeal
  let T := Localization.AtPrime q
  have : IsDiscreteValuationRing L := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R p.ne_bot L
  let e : L ≃ₐ[R] T := IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers (algebraMap k[X] R f)) q
  have : IsDomain T := e.toRingEquiv.symm.isDomain_iff.mpr inferInstance
  have : IsDiscreteValuationRing T := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e
  have nz : algebraMap R L g ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R L)).mpr hg
  change Ring.ord T (algebraMap A T (algebraMap R A g)) = Ring.ord L (algebraMap R L g)
  rw [← IsScalarTower.algebraMap_apply,← e.commutes]
  exact dvrOrder_map_equiv e.toRingEquiv _ nz

/-- Ordinary local orders of one numerator at all branches of the contact
construction. The unmarked branches of the simple fibre contribute one
each. No moving mark coincides with any of these fixed branches. -/
theorem completeFibreContact_affineOrders (f : k[X]) (s : Finset k)
    {c : k} (o : (rationalParameterIdeal c).primesOver R)
    {F Γ ν : Type} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
    (e : R →ₐ[k] F) (v : ν → Valuation F Γ) (family : CompleteFibreContact f s o e v) :
    let A := localizedParameterChart R f
    let I := fullFibreMarks R s
    let J := {p : (rationalParameterIdeal c).primesOver R // p ≠ o}
    let den := algebraMap k[X] R ((X - C c) * (s.prod fun u ↦ X - C u) ^ 2)
    ∃ (x₀ : A →ₐ[k] k) (V : (Spec (.of A)).Opens),
      (∀ r, x₀ (algebraMap R A r) = parameterFibrePoint o r) ∧
      Spec.map (CommRingCat.ofHom x₀.toRingHom) (IsLocalRing.closedPoint k) ∈ V ∧
      ∀ x : A →ₐ[k] k, Spec.map (CommRingCat.ofHom x.toRingHom) (IsLocalRing.closedPoint k) ∈ V →
        ∃ (y : I → A →ₐ[k] k) (g : R), g ≠ 0 ∧ (∀ j, v j (e g / e den) ≤ 1) ∧
          let z : Option I ⊕ J → R →ₐ[k] k := Sum.elim
            (fun i ↦ (Option.elim' x y i).comp (IsScalarTower.toAlgHom k R A)) (fun j ↦ parameterFibrePoint j.val)
          let p := fun i ↦ affineEvaluationPrime (z i)
          Function.Injective p ∧ ∀ i,
            ((Sum.elim (Option.elim' 1 (fun _ ↦ 2)) (fun _ ↦ 1) i : ℕ) : ℕ∞) ≤
              Ring.ord (Localization.AtPrime (p i).asIdeal) (algebraMap R _ g) := by
  let A := localizedParameterChart R f
  let I := fullFibreMarks R s
  let J := {p : (rationalParameterIdeal c).primesOver R // p ≠ o}
  let r := IsScalarTower.toAlgHom k R A
  obtain ⟨x₀,V,hx₀,mem,pts⟩ := family
  refine ⟨x₀,V,hx₀,mem,fun x hx ↦ ?_⟩
  obtain ⟨y,g,distinct,apart,nz,aux,infty,one,two⟩ := pts x hx
  let m (i : Option I) := Option.elim' x y i
  let z : Option I ⊕ J → R →ₐ[k] k := Sum.elim (fun i ↦ (m i).comp r) (fun j ↦ parameterFibrePoint j.val)
  have inj : Function.Injective z := by
    rintro (i|i) (j|j) eq
    · have same : m i = m j := IsLocalization.algHom_ext (Submonoid.powers (algebraMap k[X] R f)) eq
      exact congrArg Sum.inl (distinct (congrArg (fun b : A →ₐ[k] k ↦ RingHom.ker b) same))
    · exact (apart i _ j.property eq).elim
    · exact (apart j _ i.property eq.symm).elim
    · have same : i.val.val = j.val.val := (parameterFibrePoint_ker i.val).symm.trans
        ((congrArg (fun b : R →ₐ[k] k ↦ RingHom.ker b) eq).trans (parameterFibrePoint_ker j.val))
      exact congrArg Sum.inr (Subtype.ext (Subtype.ext same))
  refine ⟨y,g,nz,infty,affineEvaluationPrime_injective.comp inj,?_⟩
  rintro (i|j)
  · have ord := chartOrder_at_contraction f (m i) g nz
    cases i with
    | none => exact ord ▸ one
    | some i => exact ord ▸ two i
  · let p := affineEvaluationPrime (parameterFibrePoint j.val)
    have np : RingHom.ker (parameterFibrePoint j.val) ≠ ⊥ := p.ne_bot
    have : IsDiscreteValuationRing (Localization.AtPrime (RingHom.ker (parameterFibrePoint j.val))) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R np _
    exact rationalPoint_simpleOrder (parameterFibrePoint j.val) g (aux _ j.property)

end DimensionGrowth.CurveInterpolation
