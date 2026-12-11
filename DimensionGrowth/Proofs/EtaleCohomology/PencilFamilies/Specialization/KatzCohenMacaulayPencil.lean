/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzGeometricPencil
import Mathlib.RingTheory.GradedAlgebra.Radical
import StacksFrontier.RingTheory.GradedAlgebra.Proj.LaurentAway
import StacksFrontier.RingTheory.Depth.RingEquiv
public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.CohenMacaulay
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization

/-! Katz, Lemma 9 (pp. 883–884). On a Cohen–Macaulay projective scheme
the codimension-two fixed section gives flatness of every dehomogenized
incidence chart over the geometric parameter line. The Laurent basis
also gives regularity on the punctured coordinate cone. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.Katz
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The associated primes of a finite Cohen–Macaulay module are minimal
over its annihilator. Stacks 031Q supplies the local depth criterion. -/
theorem minimal_associated_of_cohenMacaulay {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (cm : Module.IsCohenMacaulay R M) :
    associatedPrimes R M ⊆ (Module.annihilator R M).minimalPrimes := by
  have minimal := (Module.forall_minimal_mem_associatedPrimes_iff_min_one_supportDim_le_depth
    (R := R) (M := M)).mpr (fun p ↦ by
      by_cases hp : p ∈ Module.support R M
      · rw [cm p hp]
        exact min_le_right _ _
      · have := Module.notMem_support_iff.mp hp
        rw [Module.supportDim_eq_bot_of_subsingleton]
        simp)
  intro p hp
  have : p.IsPrime := hp.isPrime
  have ha : Module.annihilator R M ≤ p := Submodule.annihilator_top (R := R) (M := M) ▸ IsAssociatedPrime.annihilator_le hp
  obtain ⟨q,hq,le⟩ := Ideal.exists_minimalPrimes_le (J := p) ha
  have hqa := Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M hq
  exact (minimal p hp).eq_of_le hqa le ▸ hq

/-- For the ring notion used by the Stacks definition of a Cohen–Macaulay
scheme, an associated prime has height zero: at that localization no
regular sequence in the maximal ideal can have positive length. -/
theorem associatedPrime_minimal_of_cmRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    (cm : IsCohenMacaulayRing R) {p : Ideal R} (hp : p ∈ associatedPrimes R R) :
    p ∈ minimalPrimes R := by
  have : p.IsPrime := hp.isPrime
  let A := Localization.AtPrime p
  have hm : IsLocalRing.maximalIdeal A ∈ associatedPrimes A A :=
    Module.associatedPrimes.mem_associatedPrimes_atPrime_of_mem_associatedPrimes hp
  have hz : localRingDepth A = 0 := by
    refine le_antisymm ?_ bot_le
    unfold localRingDepth
    apply iSup_le
    rintro ⟨l,mem,reg⟩
    cases l with
    | nil => simp
    | cons x xs =>
      have bad : x ∈ ⋃ P ∈ associatedPrimes A A, (P : Set A) :=
        Set.mem_iUnion₂.mpr ⟨_,hm,mem x (List.mem_cons_self ..)⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at bad
      exact False.elim (bad ((RingTheory.Sequence.isWeaklyRegular_cons_iff A x xs).mp reg.1).1)
  have eq : (localRingDepth A : WithBot ℕ∞) = ringKrullDim A := cm p
  rw [hz, IsLocalization.AtPrime.ringKrullDim_eq_height p A] at eq
  exact Ideal.height_eq_zero_iff.mp (WithBot.coe_injective eq.symm)

private theorem localRingDepth_eq_depth (R : Type*) [CommRing R] [IsLocalRing R] :
    localRingDepth R = Module.depth R (IsLocalRing.maximalIdeal R) R := by
  have ne : IsLocalRing.maximalIdeal R • (⊤ : Submodule R R) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal R).ne_top
  simp only [localRingDepth, Module.depth, ite_eq_right ne, iSup_subtype, Set.mem_ofPred_eq]

private theorem cmLocal_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) : IsCohenMacaulayLocalRingPropForm A ↔ IsCohenMacaulayLocalRingPropForm B := by
  unfold IsCohenMacaulayLocalRingPropForm
  rw [localRingDepth_eq_depth A,localRingDepth_eq_depth B,
    Module.depth_self_eq_of_ringEquiv e,ringKrullDim_eq_of_ringEquiv e]

/-- Apply the affine criterion of Stacks 02IQ on a prescribed trivializing
chart of the projective scheme in (H1′). Localizations in overlapping
charts are compared with the stalk of the same point. -/
theorem cmScheme_affineSections {Y : Scheme.{0}} (cm : AlgebraicGeometry.IsCohenMacaulay Y)
    (U : Y.affineOpens) : ∃ h : IsNoetherianRing Γ(Y,U.val), @IsCohenMacaulayRing Γ(Y,U.val) _ h := by
  classical
  choose V hV hN hcm using cm.exists_affineOpen
  have cover : (⨆ x : Y, (V x).val) = ⊤ :=
    top_unique (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hV x⟩)
  have hY := (isLocallyNoetherian_iff_of_iSup_eq_top cover).mpr hN
  let := hY.component_noetherian U
  refine ⟨inferInstance,?_⟩
  intro P hP
  let p : PrimeSpectrum Γ(Y,U.val) := ⟨P,hP⟩
  let x := U.property.fromSpec p
  have hx : x ∈ U.val := by
    change U.property.fromSpec p ∈ (U.val : Set Y)
    rw [← U.property.range_fromSpec]
    exact ⟨p,rfl⟩
  let := Y.presheaf.algebra_section_stalk (U := U.val) ⟨x,hx⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk x) P := U.property.isLocalization_stalk' p hx
  let Q := ((V x).property.primeIdealOf ⟨x,hV x⟩).asIdeal
  let := hN x
  let := Y.presheaf.algebra_section_stalk (U := (V x).val) ⟨x,hV x⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk x) Q := (V x).property.isLocalization_stalk ⟨x,hV x⟩
  let e := (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Y.presheaf.stalk x)).toRingEquiv.trans
    (IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk x) (Localization.AtPrime P)).toRingEquiv
  exact (cmLocal_ringEquiv e).mp (hcm x Q)

/-- The stalk of a locally Noetherian Cohen–Macaulay scheme has depth
equal to its Krull dimension. The affine chart is the one supplied by
the scheme-theoretic Cohen–Macaulay hypothesis. -/
theorem cmScheme_stalk_depth {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (cm : AlgebraicGeometry.IsCohenMacaulay Y) (x : Y) :
    (Module.depth (Y.presheaf.stalk x) (IsLocalRing.maximalIdeal (Y.presheaf.stalk x))
      (Y.presheaf.stalk x) : WithBot ℕ∞) = ringKrullDim (Y.presheaf.stalk x) := by
  obtain ⟨U,hx,hN,hcm⟩ := cm.exists_affineOpen x
  let := hN
  let Q := (U.property.primeIdealOf ⟨x,hx⟩).asIdeal
  let := Y.presheaf.algebra_section_stalk (U := U.val) ⟨x,hx⟩
  let : IsLocalization.AtPrime (Y.presheaf.stalk x) Q := U.property.isLocalization_stalk ⟨x,hx⟩
  let e := (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Y.presheaf.stalk x)).toRingEquiv
  have h : IsCohenMacaulayLocalRingPropForm (Y.presheaf.stalk x) := (cmLocal_ringEquiv e).mp (hcm Q)
  rw [← localRingDepth_eq_depth]
  exact h

/-- The complement of a fibre equation is dense exactly when the equation
misses every minimal prime, also for nonreduced rings. -/
theorem dense_basicOpen_iff_avoids_minimalPrimes {A : Type*} [CommRing A] (r : A) :
    Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)) ↔ ∀ p ∈ minimalPrimes A, r ∉ p := by
  let f := algebraMap A (Localization.Away r)
  have range := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
  rw [← range]
  change DenseRange (PrimeSpectrum.comap f) ↔ _
  rw [PrimeSpectrum.denseRange_comap_iff_minimalPrimes]
  simp only [f,range]
  rfl

/-- On any affine chart of the Cohen–Macaulay scheme, a section invertible
on a dense open is a nonzero divisor. -/
theorem cmScheme_affine_member_regular {Y : Scheme.{0}} (cm : AlgebraicGeometry.IsCohenMacaulay Y)
    (U : Y.affineOpens) (r : Γ(Y,U.val))
    (dense : Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Γ(Y,U.val)))) :
    r ∈ nonZeroDivisors Γ(Y,U.val) := by
  obtain ⟨noeth,hr⟩ := cmScheme_affineSections cm U
  let := noeth
  have reg : IsSMulRegular Γ(Y,U.val) r := by
    by_contra bad
    have mem : r ∈ ⋃ p ∈ associatedPrimes Γ(Y,U.val) Γ(Y,U.val), (p : Set Γ(Y,U.val)) := by
      rwa [biUnion_associatedPrimes_eq_compl_regular]
    obtain ⟨p,hp,h⟩ := Set.mem_iUnion₂.mp mem
    exact (dense_basicOpen_iff_avoids_minimalPrimes r).mp dense p (associatedPrime_minimal_of_cmRing hr hp) h
  exact mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ reg.right_eq_zero_of_smul ((mul_comm ..).trans hx)

/-- In a trivialization on any affine chart of (H1′), denseness of the
complement of every geometric fibre divisor gives the flat pencil chart. -/
theorem cmScheme_pencilChart_flat {Y : Scheme.{0}} (cm : AlgebraicGeometry.IsCohenMacaulay Y)
    (U : Y.affineOpens) {k : Type} [Field k] [IsAlgClosed k] [Algebra k Γ(Y,U.val)]
    (H L G : Γ(Y,U.val)) (dense : ∀ t : k, Dense (PrimeSpectrum.basicOpen
      (H - algebraMap k _ t * L * G) : Set (PrimeSpectrum Γ(Y,U.val)))) :
    Flat (Spec.map (CommRingCat.ofHom (parameterProjection (k := k)
      (Polynomial.C H - Polynomial.X * Polynomial.C L * Polynomial.C G)))) :=
  pencilChart_flat H L G fun t ↦ cmScheme_affine_member_regular cm U _ (dense t)

/-- Denseness of a principal open in the affine cone descends to Proj.
Every relevant homogeneous prime specializes from the homogeneous core
of a minimal prime contained in it. -/
theorem proj_dense_basicOpen_of_cone {A : Type*} [CommRing A] {σ : Type*}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (r : A) (miss : ∀ p ∈ minimalPrimes A, r ∉ p) :
    Dense (ProjectiveSpectrum.basicOpen 𝒜 r : Set (ProjectiveSpectrum 𝒜)) := by
  intro x
  obtain ⟨p,hp,le⟩ := Ideal.exists_minimalPrimes_le (J := x.asHomogeneousIdeal.toIdeal) bot_le
  have : p.IsPrime := hp.isPrime
  let q : ProjectiveSpectrum 𝒜 := ⟨p.homogeneousCore 𝒜,hp.isPrime.homogeneousCore,
    fun h ↦ x.not_irrelevant_le (le_trans h ((p.toIdeal_homogeneousCore_le 𝒜).trans le))⟩
  have mem : q ∈ ProjectiveSpectrum.basicOpen 𝒜 r := fun hr ↦ miss p hp (p.toIdeal_homogeneousCore_le 𝒜 hr)
  exact closure_mono (Set.singleton_subset_iff.mpr mem)
    ((ProjectiveSpectrum.le_iff_mem_closure 𝒜 q x).mp ((p.toIdeal_homogeneousCore_le 𝒜).trans le))

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the geometric projective scheme cut out by the given equations,
the locus where each pencil member is nonzero is dense by (H2). -/
theorem pencilMember_dense_on_Proj {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k)) {H L : Poly k n}
    (dim : ∀ P ∈ I.toIdeal.minimalPrimes, affineDim (zeroLocus k P) = ↑(d+2))
    (lin : eval 0 L = 0)
    (base : dimAtMost {x | x ∈ zeroLocus k I.toIdeal ∧ eval x L = 0 ∧ eval x H = 0} d)
    (G : Poly k n) (t : k) :
    Dense (ProjectiveSpectrum.basicOpen (quotientPieces I) (Ideal.Quotient.mk I.toIdeal
      (H - C t * L * G)) : Set (ProjectiveSpectrum (quotientPieces I))) := by
  apply proj_dense_basicOpen_of_cone
  intro p hp
  have h : p.comap (Ideal.Quotient.mk I.toIdeal) ∈ I.toIdeal.minimalPrimes := by
    rw [Ideal.minimalPrimes_eq_comap]
    exact ⟨p,hp,rfl⟩
  exact pencilMember_avoids_minimalPrimes _ I.isHomogeneous dim lin base G t _ h

/-- If a homogeneous equation is nonzero on a dense open of a
Cohen–Macaulay Proj, its dehomogenization on every positive-degree
standard chart is a nonzero divisor. For a degree-one coordinate this
is the local equation itself. -/
theorem projectiveChart_fraction_regular {A : Type} [CommRing A] {σ : Type}
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (cm : AlgebraicGeometry.IsCohenMacaulay (Proj 𝒜))
    {f g : A} {m d : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (hg : g ∈ 𝒜 d) (hd : 0 < d)
    (dense : Dense (Proj.basicOpen 𝒜 g : Set (Proj 𝒜))) :
    HomogeneousLocalization.Away.isLocalizationElem hf hg ∈
      nonZeroDivisors (HomogeneousLocalization.Away 𝒜 f) := by
  let U : (Proj 𝒜).affineOpens := ⟨Proj.basicOpen 𝒜 f, Proj.isAffineOpen_basicOpen 𝒜 f hf hm⟩
  let e := (Proj.basicOpenIsoAway 𝒜 f hf hm).commRingCatIsoToRingEquiv
  let r := HomogeneousLocalization.Away.isLocalizationElem hf hg
  have h₁ := dense.preimage (Proj.awayι 𝒜 f hf hm).isOpenEmbedding.isOpenMap
  have h₂ : Dense (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f))) := by
    rw [← Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hf hm hg hd]
    exact h₁
  have h₃ := h₂.preimage (PrimeSpectrum.isHomeomorph_comap_of_bijective e.bijective).isOpenMap
  exact mem_nonZeroDivisors_of_injective (f := e.toRingHom) e.injective
    (cmScheme_affine_member_regular cm U (e r) h₃)

open HomogeneousLocalization

/-- On a degree-one coordinate chart, the local pencil has exactly the
equation H/f^d − T D/f^d. Regularity of all its geometric members on the
Cohen–Macaulay Proj gives flatness of this affine incidence scheme. -/
theorem proj_pencilChart_flat {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜] (cm : AlgebraicGeometry.IsCohenMacaulay (Proj 𝒜))
    {f H D : A} {d : ℕ} (hf : f ∈ 𝒜 1) (hH : H ∈ 𝒜 d) (hD : D ∈ 𝒜 d) (hd : 0 < d)
    (dense : ∀ t : k, Dense (Proj.basicOpen 𝒜 (H - t • D) : Set (Proj 𝒜))) :
    letI := ((fromZeroRingHom 𝒜 (.powers f)).comp (algebraMap k (𝒜 0))).toAlgebra
    (parameterProjection (k := k) (Polynomial.C (Away.isLocalizationElem hf hH) -
      Polynomial.X * Polynomial.C (Away.isLocalizationElem hf hD))).Flat := by
  let := ((fromZeroRingHom 𝒜 (.powers f)).comp (algebraMap k (𝒜 0))).toAlgebra
  apply parameterProjection_flat
  intro t
  have mem := (𝒜 d).sub_mem hH ((𝒜 d).smul_mem t hD)
  have reg := projectiveChart_fraction_regular 𝒜 cm hf Nat.zero_lt_one mem hd (dense t)
  have eq : Away.isLocalizationElem hf mem = Away.isLocalizationElem hf hH -
      algebraMap k (Away 𝒜 f) t * Away.isLocalizationElem hf hD := by
    apply val_injective
    have scalar : (algebraMap k (Away 𝒜 f) t).val = algebraMap A (Localization.Away f) (algebraMap k A t) := by
      change Localization.mk _ 1 = _
      rw [Localization.mk_eq_mk',IsLocalization.mk'_one]
      rfl
    simp only [val_sub,val_mul,scalar,Away.isLocalizationElem,Away.val_mk,pow_one,
      Localization.mk_eq_mk',Algebra.smul_def]
    let den : Submonoid.powers f := ⟨f^d,d,rfl⟩
    have expand (x : A) := IsLocalization.mk'_eq_mul_mk'_one (S := Localization.Away f) x den
    rw [expand (H - algebraMap k A t * D), expand H, expand D,map_sub,map_mul]
    ring
  rw [eq] at reg
  simpa only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] using reg

/-- On the punctured coordinate cone the same homogeneous fibre equation
is regular after ordinary localization. The Laurent basis in the Stacks Proj construction
makes the cone chart free over its degree-zero subring. -/
theorem localizedCone_member_regular {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (cm : AlgebraicGeometry.IsCohenMacaulay (Proj 𝒜)) {f g : A} {d : ℕ}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 d) (hd : 0 < d)
    (dense : Dense (Proj.basicOpen 𝒜 g : Set (Proj 𝒜))) :
    algebraMap A (Localization.Away f) g ∈ nonZeroDivisors (Localization.Away f) := by
  let B := Away 𝒜 f
  let Z := Localization.Away f
  let := Module.Free.of_basis (Stacks.GradedLaurent.basisZpow 𝒜 hf)
  have flat : (algebraMap B Z).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  have reg := flat.map_mem_nonZeroDivisors (projectiveChart_fraction_regular 𝒜 cm hf Nat.zero_lt_one hg hd dense)
  let den : Submonoid.powers f := ⟨f^d,d,rfl⟩
  have hden : IsUnit (algebraMap A Z den) := IsLocalization.map_units Z den
  have mem : IsLocalization.mk' Z g den ∈ nonZeroDivisors Z := by
    change (Away.isLocalizationElem hf hg).val ∈ nonZeroDivisors (Localization.Away f) at reg
    simpa only [Away.isLocalizationElem,Away.val_mk,pow_one,Localization.mk_eq_mk'] using reg
  rw [← IsLocalization.mk'_spec Z g den]
  exact mul_mem mem hden.mem_nonZeroDivisors

/-- Under Katz (H1′) and the cone dimension form of (H2), every standard
degree-one chart of the geometric incidence family is flat. The section G
enters only through the homogeneous form D = LG. -/
theorem geometricPencilChart_flat_of_cm {k : Type} [Field k] [IsAlgClosed k] {n b d : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin n) k))
    (cm : AlgebraicGeometry.IsCohenMacaulay (Proj (quotientPieces I)))
    {H L G : Poly k n} (hH : H.IsHomogeneous d) (hD : (L*G).IsHomogeneous d) (hd : 0 < d)
    (dim : ∀ P ∈ I.toIdeal.minimalPrimes, affineDim (zeroLocus k P) = ↑(b+2))
    (lin : eval 0 L = 0)
    (base : dimAtMost {x | x ∈ zeroLocus k I.toIdeal ∧ eval x L = 0 ∧ eval x H = 0} b)
    {f : Poly k n ⧸ I.toIdeal} (hf : f ∈ quotientPieces I 1) :
    let 𝒜 := quotientPieces I
    letI := ((fromZeroRingHom 𝒜 (.powers f)).comp (algebraMap k (𝒜 0))).toAlgebra
    let h : Ideal.Quotient.mk I.toIdeal H ∈ 𝒜 d := ⟨H,hH,rfl⟩
    let g : Ideal.Quotient.mk I.toIdeal (L*G) ∈ 𝒜 d := ⟨L*G,hD,rfl⟩
    (parameterProjection (k := k) (Polynomial.C (Away.isLocalizationElem hf h) -
      Polynomial.X * Polynomial.C (Away.isLocalizationElem hf g))).Flat := by
  apply proj_pencilChart_flat (quotientPieces I) cm hf _ _ hd
  intro t
  have eq : Ideal.Quotient.mk I.toIdeal (H - C t * L * G) =
      Ideal.Quotient.mk I.toIdeal H - t • Ideal.Quotient.mk I.toIdeal (L*G) := by
    rw [map_sub,mul_assoc,← MvPolynomial.smul_eq_C_mul]
    rfl
  rw [←eq]
  exact pencilMember_dense_on_Proj I dim lin base G t

namespace ProjectivePencil
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {n r d : ℕ}
  (F : ProjectivePencil k n r)
local notation "P" => MvPolynomial (Fin (n+1)) k
local notation "PΩ" => MvPolynomial (Fin (n+1)) Ω
local notation "I" => F.geometricIdeal (Ω := Ω)
local notation "extPoly" => map (algebraMap k Ω) (σ := Fin (n+1))

/-- In the Cohen–Macaulay coordinate-cone case the associated-prime
condition follows from depth. The remaining assumptions are the geometric
component dimensions and the codimension of the fixed base section. -/
theorem projection_flat_of_cohenMacaulayCone (L G : P) (fact : F.D = L * G)
    (cm : Module.IsCohenMacaulay PΩ (PΩ ⧸ I))
    (dim : ∀ J ∈ (I).minimalPrimes, affineDim (zeroLocus Ω J) = ↑(d+2))
    (lin : eval 0 (extPoly L) = 0)
    (base : dimAtMost {x | x ∈ zeroLocus Ω I ∧ eval x (extPoly L) = 0 ∧ eval x (extPoly F.H) = 0} d) :
    Flat F.projection := by
  apply F.projection_flat_of_unmixed L G fact _ dim lin base
  simpa only [Ideal.annihilator_quotient] using minimal_associated_of_cohenMacaulay cm

end ProjectivePencil
end DimensionGrowth.Katz
