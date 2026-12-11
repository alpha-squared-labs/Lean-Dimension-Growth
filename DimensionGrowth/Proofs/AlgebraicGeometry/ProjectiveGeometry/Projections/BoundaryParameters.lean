/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.BoundaryGeneration
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.NormalBoundary
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! Faithfulness of the projection on a flat cone with a generic boundary point. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

/-- The Hilbert function of a projective curve eventually grows over every fixed positive step, by
the positive slope of its Hilbert polynomial. -/
theorem curveHilbert_grows {k : Type*} [Field k] {n e : ℕ} {I : Ideal (Poly k n)}
    (h : DimDegree I 1 e) {m : ℕ} (hm : 0 < m) (D : ℕ) :
    ∃ t ≥ D, m ≤ t ∧ hilbertFunction I (t-m) < hilbertFunction I t := by
  obtain ⟨p, hp, hd, hc, T, hT⟩ := h
  have ha : p.coeff 1 = (e : ℚ) := by simpa only [Polynomial.leadingCoeff, hd, Nat.factorial_one,
    Nat.cast_one, mul_one] using hc
  have he : 0 < e := by
    by_contra! hz
    have h₀ := (Polynomial.leadingCoeff_ne_zero.mpr hp)
    rw [Polynomial.leadingCoeff, hd, ha, Nat.eq_zero_of_le_zero hz, Nat.cast_zero] at h₀
    exact h₀ rfl
  have form (v : ℕ) : p.eval (v : ℚ) = (e : ℚ)*v + p.coeff 0 := by
    have hdeg : p.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree hp, hd]; rfl
    calc
      _ = (Polynomial.C (p.coeff 1)*Polynomial.X+Polynomial.C (p.coeff 0)).eval (v:ℚ) :=
        congrArg (Polynomial.eval (v:ℚ)) (Polynomial.eq_X_add_C_of_degree_le_one hdeg)
      _ = _ := by simp [ha]
  let t := T+D+m
  have ht : t-m = T+D := Nat.add_sub_cancel ..
  refine ⟨t, by dsimp [t]; omega, by dsimp [t]; omega, ?_⟩
  have h₁ := hT t (by dsimp [t]; omega)
  have h₂ := hT (t-m) (by omega)
  rw [form] at h₁ h₂
  rw [ht] at h₂ ⊢
  have hpos : (0:ℚ) < (e:ℚ)*m := mul_pos (by exact_mod_cast he) (by exact_mod_cast hm)
  have H : (hilbertFunction I (T+D):ℚ) < hilbertFunction I t := by
    rw [← h₁, ← h₂]; dsimp [t]; push_cast; linarith
  exact_mod_cast H

/-- If the two cutting forms generate the high pieces of the contraction,
the hyperplane coordinate cannot vanish identically on the generic curve.
Otherwise multiplication by the other form spans each high piece from the
lower one, contradicting the slope of the Hilbert polynomial. -/
theorem curveBoundary_coordinate_nonzero {R k : Type*} [CommRing R] [Field k] {n e m D : ℕ}
    (ι : R →+* k) (I : Ideal (Poly k n)) (curve : DimDegree I 1 e) (x H : Poly R n)
    (hm : 0 < m)
    (high : ∀ t ≥ D, ∀ f : Poly R n, f.IsHomogeneous t → ∃ a b : Poly R n,
      a.IsHomogeneous (t-1) ∧ b.IsHomogeneous (t-m) ∧ map ι (f-(a*x+b*H)) ∈ I) :
    map ι x ∉ I := by
  classical
  intro hzero
  obtain ⟨t, ht, -, hgrows⟩ := curveHilbert_grows curve hm D
  let q := Ideal.Quotient.mkₐ k I
  let V (s : ℕ) := (homogeneousSubmodule (Fin n) k s).map q.toLinearMap
  let W := (V (t-m)).map (LinearMap.mulRight k (q (map ι H)))
  have hx : q (map ι x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hzero
  have hle : V t ≤ W := by
    rintro _ ⟨f, hf, rfl⟩
    change f.IsHomogeneous t at hf
    have mon (d : Fin n →₀ ℕ) (hd : d ∈ f.support) : q (monomial d (1:k)) ∈ W := by
      have he := hf.degree_eq_sum_deg_support hd
      obtain ⟨a,b,-,hb,hab⟩ := high t ht (monomial d 1) (isHomogeneous_monomial _ he.symm)
      have heq : q (map ι (monomial d (1:R)-(a*x+b*H))) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hab
      simp only [map_sub, map_add, map_mul, map_monomial, map_one, hx, mul_zero,
        zero_add, sub_eq_zero] at heq
      exact ⟨q (map ι b), ⟨map ι b, hb.map ι, rfl⟩, heq.symm⟩
    change q f ∈ W
    rw [f.as_sum, map_sum]
    apply W.sum_mem
    intro d hd
    simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
      W.smul_mem (f.coeff d) (mon d hd)
  have : Module.Finite k (V t) := Module.Finite.map _ _
  have : Module.Finite k (V (t-m)) := Module.Finite.map _ _
  have : Module.Finite k W := Module.Finite.map _ _
  exact hgrows.not_ge ((Submodule.finrank_mono hle).trans (Submodule.finrank_map_le ..))

/-- The homogeneous cone contains the entire line of scalar multiples of a
point. Keeping the scalar as an indeterminate also works over a finite field. -/
@[expose] def boundaryRay {R k : Type*} [CommRing R] [CommRing k] {n : ℕ} (ι : R →+* k)
    (z : Vec k n) : Poly R n →+* Polynomial k :=
  eval₂Hom (Polynomial.C.comp ι) (fun i ↦ Polynomial.X * Polynomial.C (z i))

theorem boundaryRay_homogeneous {R k : Type*} [CommRing R] [CommRing k] {n t : ℕ}
    (ι : R →+* k) (z : Vec k n) (f : Poly R n) (hf : f.IsHomogeneous t) :
    boundaryRay ι z f = Polynomial.X^t * Polynomial.C (eval₂ ι z f) := by
  change eval₂ (Polynomial.C.comp ι) ((Polynomial.X : Polynomial k) • (Polynomial.C ∘ z)) f = _
  rw [eval₂_eq_eval_map, (hf.map _).eval_smul]
  congr 1
  rw [eval_map]
  exact (map_eval₂Hom ι z Polynomial.C f).symm

/-- Evaluation on the formal boundary line descends to the contraction of
the generic homogeneous ideal. -/
theorem boundaryRay_flat {R K E : Type*} [CommRing R] [Field K] [Field E] [Algebra K E]
    {n : ℕ} (ι : R →+* K) (I : Ideal (Poly K n)) (hI : IsProjectiveIdeal I)
    (z : Vec E n) (hz : z ∈ zeroLocus E I) :
    I.comap (map ι) ≤ RingHom.ker (boundaryRay ((algebraMap K E).comp ι) z) := by
  intro p hp
  have cp (t : ℕ) : map ι (homogeneousComponent t p) ∈ I := by
    rw [boundary_map_homogeneousComponent]; exact hI.1 _ hp _
  have hv (t : ℕ) : boundaryRay ((algebraMap K E).comp ι) z (homogeneousComponent t p) = 0 := by
    rw [boundaryRay_homogeneous _ _ _ (homogeneousComponent_isHomogeneous t p),
      ← eval₂_map, show eval₂ (algebraMap K E) z (map ι (homogeneousComponent t p)) = 0 from hz _ (cp t),
      map_zero, mul_zero]
  rw [RingHom.mem_ker, ← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun t _ ↦ hv t

/-- With parameters ordered as H and then X₀, use the boundary line to
test the constant coefficient in X₀. Cancel the maximal common power of X₀
in the generic domain before testing that coefficient. -/
theorem boundaryParameters_injective {R A k : Type*} [CommRing R] [IsDomain R] [CommRing A]
    [IsDomain A] [Field k] (u : R →+* A) (ι : R →+* k) (hi : Function.Injective ι)
    (x H : A) (hx : x ≠ 0) (ray : A →+* Polynomial k) (hu : ray.comp u = Polynomial.C.comp ι)
    (hrx : ray x = 0) (hrH : 0 < (ray H).natDegree) :
    Function.Injective (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom u H) x) := by
  classical
  let v := Polynomial.eval₂RingHom u H
  let w := Polynomial.eval₂RingHom v x
  have test (p : Polynomial R) : ray (v p) = (p.map ι).comp (ray H) := by
    change ray (p.eval₂ u H) = (p.map ι).eval₂ Polynomial.C (ray H)
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, hu]
  have nonzero (p : Polynomial R) (hp : ray (v p) = 0) : p = 0 := by
    rw [test, Polynomial.comp_eq_zero_iff] at hp
    rcases hp with h | ⟨_,h⟩
    · exact (Polynomial.map_eq_zero_iff hi).mp h
    · have hdeg := congrArg Polynomial.natDegree h
      simp only [Polynomial.natDegree_C] at hdeg
      omega
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  by_contra hn
  obtain ⟨g, he, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hn 0
  simp only [map_zero, sub_zero] at he hnd
  change w p = 0 at hp
  rw [he, map_mul, map_pow, show w Polynomial.X = x from Polynomial.eval₂_X ..] at hp
  have hg := (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ hx)
  have hg' := congrArg ray hg
  change ray (g.eval₂ v x) = ray 0 at hg'
  rw [Polynomial.hom_eval₂, hrx, Polynomial.eval₂_at_zero, ray.map_zero] at hg'
  exact hnd (Polynomial.X_dvd_iff.mpr (nonzero _ hg'))

/-- A finite homogeneous cut on the flat model forces divisibility at a
generic boundary point with values in a normal domain. The slopes of the
generic Hilbert function and the line through the point certify that the
two parameters form a polynomial subring. -/
theorem flatCurveBoundary_divides {R K D E : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CharZero R] [Field K] [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [Field E] [Algebra K E] {n e m M : ℕ}
    (ι : R →+* K) (hi : Function.Injective ι) (I : Ideal (Poly K n))
    (hI : IsProjectiveIdeal I) (curve : DimDegree I 1 e)
    (j : R →+* D) (σ : D →+* E) (hσ : Function.Injective σ)
    (compat : σ.comp j = (algebraMap K E).comp ι)
    (z : Vec D n) (hz : σ ∘ z ∈ zeroLocus E I) (zn : z ≠ 0)
    (x H a c : Poly R n) (xhom : x.IsHomogeneous 1) (hH : H.IsHomogeneous m) (hm : 0 < m)
    (high : ∀ t ≥ M, ∀ f : Poly R n, f.IsHomogeneous t → ∃ u v : Poly R n,
      u.IsHomogeneous (t-1) ∧ v.IsHomogeneous (t-m) ∧ map ι (f-(u*x+v*H)) ∈ I)
    {π : R} (hπ : Prime π) (hjπ : j π ≠ 0) (xzero : eval₂ j z x = 0)
    (he : map ι (x*a-C π*c) ∈ I) : j π ∣ eval₂ j z a := by
  classical
  let J := I.comap (map ι)
  let A := Poly R n ⧸ J
  let : I.IsPrime := hI.2.1
  let : J.IsPrime := Ideal.comap_isPrime _ I
  let p := Ideal.Quotient.mkₐ R J
  let v := eval₂Hom j z
  let fE := (algebraMap K E).comp ι
  let w := eval₂Hom fE (σ ∘ z)
  have specialize (g : Poly R n) : σ (v g) = w g := by
    change σ (eval₂Hom j z g) = _
    rw [map_eval₂Hom, compat]
    rfl
  have vanishes (g : Poly R n) (hg : g ∈ J) : w g = 0 := by
    simpa only [w, fE, coe_eval₂Hom, aeval_def, eval₂_map] using hz _ hg
  let f := Ideal.Quotient.lift J v (fun g hg ↦
    (map_eq_zero_iff σ hσ).mp ((specialize g).trans (vanishes g hg)))
  let l := Ideal.Quotient.lift J (boundaryRay fE (σ ∘ z))
    (boundaryRay_flat ι I hI (σ ∘ z) hz)
  have wx : w x = 0 := by rw [← specialize]; exact (congrArg σ xzero).trans σ.map_zero
  have wH : w H ≠ 0 := by
    intro h
    apply zn
    funext i
    obtain ⟨u,v,-,-,hrel⟩ := high (M+1) (by omega) ((X i)^(M+1)) (isHomogeneous_X_pow ..)
    have hzero := vanishes _ hrel
    simp only [map_sub, map_add, map_mul, map_pow, wx, h, mul_zero, add_zero,
      sub_zero, w, eval₂Hom_X', Function.comp_apply] at hzero
    exact (map_eq_zero_iff σ hσ).mp (eq_zero_of_pow_eq_zero hzero)
  have rayconst : l.comp (algebraMap R A) = Polynomial.C.comp fE := by
    apply RingHom.ext
    intro b
    change boundaryRay fE (σ ∘ z) (C b) = _
    simp [boundaryRay]
  have rayx : l (p x) = 0 := by
    change boundaryRay fE (σ ∘ z) x = 0
    rw [boundaryRay_homogeneous _ _ _ xhom, show eval₂ fE (σ ∘ z) x = 0 from wx,
      map_zero, mul_zero]
  have rayH : 0 < (l (p H)).natDegree := by
    change 0 < (boundaryRay fE (σ ∘ z) H).natDegree
    rw [boundaryRay_homogeneous _ _ _ hH, mul_comm,
      Polynomial.natDegree_C_mul_X_pow _ _ (show eval₂ fE (σ ∘ z) H ≠ 0 from wH)]
    exact hm
  let B := Polynomial (Polynomial R)
  let φ := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap R A) (p H)) (p x)
  let : Algebra B A := φ.toAlgebra
  let : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' (by
    ext b
    change _ = φ (Polynomial.C (Polynomial.C b))
    simp [φ])
  have hxp : p x ≠ 0 := fun h ↦ curveBoundary_coordinate_nonzero ι I curve x H hm high
    (show x ∈ J from Ideal.Quotient.eq_zero_iff_mem.mp h)
  let : Module.IsTorsionFree B A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (boundaryParameters_injective _ fE ((algebraMap K E).injective.comp hi) _ _ hxp l rayconst rayx rayH)
  let : Module.Finite B A := boundaryProjection_finite p Ideal.Quotient.mk_surjective x H
    Polynomial.X (Polynomial.C Polynomial.X) (Polynomial.eval₂_X ..).symm (by
      change _ = φ (Polynomial.C Polynomial.X)
      simp only [φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X])
    hm (fun t ht g hg ↦ by
      obtain ⟨u,v,hu,hv,he⟩ := high t ht g hg
      exact ⟨u,v,hu,hv,sub_eq_zero.mp ((p.map_sub ..) ▸ (Ideal.Quotient.eq_zero_iff_mem.mpr he))⟩)
  let πB : B := Polynomial.C (Polynomial.C π)
  have hπB : Prime πB := Polynomial.prime_C_iff.mpr (Polynomial.prime_C_iff.mpr hπ)
  have hnd : ¬πB ∣ Polynomial.X := by
    intro h
    have hc := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h 1
    rw [Polynomial.coeff_X_one] at hc
    exact (Polynomial.prime_C_iff.mpr hπ).not_isUnit (isUnit_of_dvd_one hc)
  have phiX : φ Polynomial.X = p x := Polynomial.eval₂_X ..
  have phiπ : φ πB = p (C π) := by
    change φ πB = (algebraMap R A) π
    simp [πB, φ]
  have rel : p (x*a-C π*c) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr he
  have eq : algebraMap B A Polynomial.X * p a = algebraMap B A πB * p c := by
    change φ _ * _ = φ _ * _
    rw [phiX, phiπ]
    simpa only [map_sub, map_mul, sub_eq_zero] using rel
  have jpi : f (algebraMap B A πB) = j π := by
    change f (φ πB) = _
    rw [phiπ]
    exact eval₂_C ..
  exact jpi ▸ finiteProjectionBoundary_specialize f hπB hnd eq (jpi ▸ hjπ)

end DimensionGrowth
