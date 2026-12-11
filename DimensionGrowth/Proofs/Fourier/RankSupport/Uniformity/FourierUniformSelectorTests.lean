/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.Uniformity.FourierUniformFibreSupportCut

/-! A bounded collection of ambient polynomial tests simultaneously
decides all opens in the relative canonical cut on a generic parameter
stratum and specializes to the original geometric cut on each fibre. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph Deligne EndpointOrthogonality
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The complement of an open in a Noetherian affine scheme is tested
by finitely many lifts to any specified surjective presentation. -/
theorem liftedOpenTests {R A : Type} [CommRing R] [CommRing A] [IsNoetherianRing A]
    (f : R →+* A) (surj : Function.Surjective f) (O : TopologicalSpace.Opens (PrimeSpectrum A)) :
    ∃ t : Finset R, ∀ x : PrimeSpectrum A, x ∉ O ↔ ∀ a ∈ t, f a ∈ x.asIdeal := by
  classical
  obtain ⟨I,eq⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp O.isOpen.isClosed_compl
  obtain ⟨v,span⟩ := I.fg_of_isNoetherianRing
  let lift (a : A) := (surj a).choose
  refine ⟨v.image lift,fun x ↦ ?_⟩
  change x ∈ (O : Set (PrimeSpectrum A))ᶜ ↔ _
  rw [eq,PrimeSpectrum.mem_zeroLocus,SetLike.coe_subset_coe,← span,Ideal.span_le]
  simp [Set.subset_def,lift,(surj _).choose_spec]

variable {A : Type} [CommRing A] [IsNoetherianRing A] {n : ℕ}
local notation "sp" φ:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin n) φ))
local notation "aff" A:arg => Spec (.of (Poly A n))

/-- The budget precedes the characteristic and the parameter point. The
tests lift to the original polynomial ring, so their weights can measure
total degrees in the joint parameter and fibre coordinates. -/
theorem canonicalSupportCut_uniformTests (W : Set (aff A)) (cons : IsConstructible W) (d : ℕ)
    (baseWeight : A → ℕ) (rowWeight : Poly A n → ℕ) :
    ∃ N : ℕ, ∀ (k : Type) [Field k] (φ : A →+* k),
      ∃ (I : Ideal A) (_ : I.IsPrime) (g : A) (rows : Finset (Poly A n)),
        I ≤ RingHom.ker φ ∧ φ g ≠ 0 ∧ baseWeight g ≤ N ∧ rows.card ≤ N ∧
        (∀ t ∈ rows, rowWeight t ≤ N) ∧
        let q := Ideal.Quotient.mk I
        let T := schemeSupportCut ((sp q) ⁻¹' W) d
        (∀ O ∈ T.opens, ∃ h ⊆ rows, ∀ x : PrimeSpectrum (Poly (A ⧸ I) n),
          x ∉ O ↔ ∀ t ∈ h, MvPolynomial.map q t ∈ x.asIdeal) ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (τ : (A ⧸ I) →+* K), τ (q g) ≠ 0 →
          ∀ S : Set (Vec K n),
            (∀ x, (sp q) ((sp τ) (CurveMarkedIdeal.parameterPoint (aeval x))) ∈ W ↔ x ∈ S) →
            T.pull (sp τ) = canonicalSupportCut K S d := by
  classical
  apply uniformBound_of_generic
  · rintro k _ φ c e le ⟨I,hI,g,t,zero,nz,bg,bt,wt,rest⟩
    exact ⟨I,hI,g,t,zero,nz,bg.trans le,bt.trans le,fun a ha ↦ (wt a ha).trans le,rest⟩
  · intro I prime
    let : I.IsPrime := prime
    let q := Ideal.Quotient.mk I
    let V := (sp q) ⁻¹' W
    let T := schemeSupportCut V d
    obtain ⟨a,nz,good⟩ := canonicalSupportCut_genericFibre V ((sp q).isConstructible_preimage cons) d
    obtain ⟨g,eq⟩ := Ideal.Quotient.mk_surjective a
    choose rows test using fun O : (aff (A ⧸ I)).Opens ↦ liftedOpenTests (MvPolynomial.map (σ:=Fin n) q)
      (MvPolynomial.map_surjective q Ideal.Quotient.mk_surjective) O
    let t := T.opens.biUnion rows
    let N := max (baseWeight g) (max t.card (t.sup rowWeight))
    refine ⟨g,fun inside ↦ nz (eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr inside),N,?_⟩
    intro k _ φ zero live
    refine ⟨I,prime,g,t,zero,live,le_max_left ..,(le_max_left ..).trans (le_max_right ..),
      fun z hz ↦ (Finset.le_sup (f := rowWeight) hz).trans ((le_max_right ..).trans (le_max_right ..)),?_,?_⟩
    · exact fun O ho ↦ ⟨rows O,Finset.subset_biUnion_of_mem rows ho,test O⟩
    · exact fun K _ _ τ hit S ↦ good K τ (eq ▸ hit) S

end DimensionGrowth.Fourier
