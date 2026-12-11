/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFibreProjectionCharts

/-! A principal open of a component avoiding the other components is
itself a principal open of the entire reduced affine scheme. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth

/-- A positive power of the cutting polynomial on the chosen component
lifts to a polynomial vanishing identically on every other component. -/
theorem phaseOpen_separatingLift {K : Type} [Field K] [IsAlgClosed K] {n : ℕ}
    (I J : Ideal (Poly K n)) (c : Poly K n)
    (avoid : ∀ x ∈ zeroLocus K J, eval x c ≠ 0 →
      ∀ Q ∈ I.minimalPrimes, Q ≠ J → x ∉ zeroLocus K Q) :
    ∃ (m : ℕ) (a : Poly K n), Ideal.Quotient.mk J a = (Ideal.Quotient.mk J c)^(m+1) ∧
      ∀ Q ∈ I.minimalPrimes, Q ≠ J → a ∈ Q := by
  classical
  let O := {Q : I.minimalPrimes // Q.val ≠ J}
  have : Finite I.minimalPrimes := (I.finite_minimalPrimes_of_isNoetherianRing _).to_subtype
  let := Fintype.ofFinite O
  let q := Ideal.Quotient.mk J
  have one (Q : O) : ∃ (r : ℕ) (u : Poly K n), u ∈ Q.val.val ∧ q u = (q c)^r := by
    have nil : c ∈ (J ⊔ Q.val.val).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K)]
      intro x hx
      by_contra nz
      exact avoid x (zeroLocus_anti_mono le_sup_left hx) nz Q.val.val Q.val.property Q.property
        (zeroLocus_anti_mono le_sup_right hx)
    obtain ⟨r,hr⟩ := nil
    obtain ⟨v,hv,u,hu,eq⟩ := Submodule.mem_sup.mp hr
    refine ⟨r,u,hu,?_⟩
    have h := congrArg q eq
    simpa only [map_add,map_pow,show q v = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hv,zero_add] using h
  choose r u mem same using one
  refine ⟨∑ Q, r Q, (∏ Q, u Q)*c,?_,?_⟩
  · change q ((∏ Q, u Q)*c) = (q c)^((∑ Q, r Q)+1)
    simp only [map_mul,map_prod,same,Finset.prod_pow_eq_pow_sum,pow_succ]
  · intro Q hQ ne
    let z : O := ⟨⟨Q,hQ⟩,ne⟩
    obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ z)
    exact Q.mul_mem_right c (hv ▸ Q.mul_mem_right v (mem z))

private theorem away_positivePower {R : Type} [CommRing R] (c : R) (m : ℕ) :
    IsLocalization.Away (c^(m+1)) (Localization.Away c) := by
  apply (IsLocalization.iff_of_le_of_exists_dvd (S := Localization.Away c) (.powers (c^(m+1))) (.powers c) ?_ ?_).mpr inferInstance
  · rintro _ ⟨i,rfl⟩
    exact ⟨(m+1)*i,pow_mul ..⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨(c^(m+1))^i,⟨i,rfl⟩,by rw [← pow_mul]; exact pow_dvd_pow c (by nlinarith)⟩

/-- Scheme-level open immersion for the actual composite from the localized
component. The principal open in the total scheme is cut out by the lift. -/
theorem phaseOpen_ambientPrincipal {A : Type} [CommRing A] {I J : Ideal A}
    (rad : I.IsRadical) (below : I ≤ J) (c a : A) (m : ℕ)
    (power : Ideal.Quotient.mk J a = (Ideal.Quotient.mk J c)^(m+1))
    (other : ∀ Q ∈ I.minimalPrimes, Q ≠ J → a ∈ Q) :
    let v := Spec.algebraMap (A ⧸ J) (Localization.Away (Ideal.Quotient.mk J c)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor below))
    IsOpenImmersion v ∧ Set.range v = (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I a) : Set (PrimeSpectrum (A ⧸ I))) := by
  dsimp only
  let f := Ideal.Quotient.factor below
  let x := Ideal.Quotient.mk I a
  let B := Localization.Away x
  let C := Localization.Away (Ideal.Quotient.mk J c)
  have eq : f x = (Ideal.Quotient.mk J c)^(m+1) := power
  have : IsLocalization.Away (f x) C := eq ▸ away_positivePower _ m
  let l := IsLocalization.Away.map B C f x
  have inj : Function.Injective l := by
    apply (IsLocalization.Away.map_injective_iff (S := B) C f x).mpr
    intro b hb
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨1,?_⟩
    change (Ideal.Quotient.mk I a)^1 * Ideal.Quotient.mk I v = 0
    rw [pow_one,← map_mul,Ideal.Quotient.eq_zero_iff_mem,← rad.radical,← Ideal.sInf_minimalPrimes]
    apply Ideal.mem_sInf.mpr
    intro Q mem
    by_cases h : Q = J
    · subst Q
      exact J.mul_mem_left a (Ideal.Quotient.eq_zero_iff_mem.mp hb)
    · exact Q.mul_mem_right v (other Q mem h)
  have surj : Function.Surjective l := by
    apply (IsLocalization.Away.map_surjective_iff B C f x).mpr
    intro b
    obtain ⟨v,rfl⟩ := Ideal.Quotient.factor_surjective below b
    exact ⟨v,0,by simp [f]⟩
  let u := CommRingCat.ofHom l
  have : IsIso u := (ConcreteCategory.isIso_iff_bijective _).mpr ⟨inj,surj⟩
  have : IsOpenImmersion (Spec.algebraMap (A ⧸ I) B) := IsOpenImmersion.of_isLocalization x
  have comm : Spec.algebraMap (A ⧸ J) C ≫ Spec.map (CommRingCat.ofHom f) = Spec.map u ≫ Spec.algebraMap (A ⧸ I) B := by
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext b
    change algebraMap (A ⧸ J) C (f b) = l (algebraMap (A ⧸ I) B b)
    simp only [l,IsLocalization.Away.map,IsLocalization.map_eq]
  rw [comm]
  refine ⟨inferInstance,?_⟩
  exact ((Surjective.surj (f := Spec.map u)).range_comp (Spec.algebraMap (A ⧸ I) B)).trans
    (PrimeSpectrum.localization_away_comap_range B x)

/-- The projection chart in the original phase calculation is an open
subscheme of the full reduced affine closure, with its original coordinates. -/
theorem FourierPhaseProjectionChartData.ambientPrincipal {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} (dim : affineDim S = e)
    (top : topComponent S C e) {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
    (chart : FourierPhaseProjectionChartData S C P e N top.2.1 y t g) :
    let K := Alg k
    let J := vanishingIdeal K C
    let q := Ideal.Quotient.mkₐ K J
    let φ := (aeval (R := K) (q ∘ y)).toRingHom
    let v := Spec.algebraMap (Poly K n ⧸ J) (Localization.Away (φ g)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (topComponent_minimalPrime dim top).le))
    ∃ (m : ℕ) (a : Poly K n), q a = (φ g)^(m+1) ∧
      (∀ Q ∈ (vanishingIdeal K S).minimalPrimes, Q ≠ J → a ∈ Q) ∧ IsOpenImmersion v ∧
      Set.range v = (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (vanishingIdeal K S) a) : Set (PrimeSpectrum (Poly K n ⧸ vanishingIdeal K S))) := by
  let K := Alg k
  let I := vanishingIdeal K S
  let J := vanishingIdeal K C
  let c := aeval y g
  let q := Ideal.Quotient.mkₐ K J
  have eq : q c = aeval (R := K) (q ∘ y) g := by
    have comp : q.comp (aeval y) = aeval (q ∘ y) := by ext i; simp
    exact DFunLike.congr_fun comp g
  obtain ⟨_,_,_,_,_,_,_,_,_,_,on,_,_⟩ := chart
  obtain ⟨m,a,power,other⟩ := phaseOpen_separatingLift I J c (fun x hx nz ↦ (on x (top.1 ▸ hx) nz).2)
  have rad : I.IsRadical := by
    intro v hv x hx
    obtain ⟨d,hd⟩ := hv
    exact eq_zero_of_pow_eq_zero (by simpa only [map_pow] using hd x hx)
  let f := Ideal.Quotient.factor (topComponent_minimalPrime dim top).le
  let openAt (w : Poly K n ⧸ J) :=
    let v := Spec.algebraMap (Poly K n ⧸ J) (Localization.Away w) ≫ Spec.map (CommRingCat.ofHom f)
    IsOpenImmersion v ∧ Set.range v = (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I a) : Set (PrimeSpectrum (Poly K n ⧸ I)))
  exact ⟨m,a,power.trans (congrArg (fun w ↦ w^(m+1)) eq),other,(congrArg openAt eq).mp
    (phaseOpen_ambientPrincipal rad (topComponent_minimalPrime dim top).le c a m power other)⟩

end DimensionGrowth
