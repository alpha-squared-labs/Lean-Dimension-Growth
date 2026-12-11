/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPolarEvaluation
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.HilbertDimension
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Funext

/-! The quadratic ideal of a spanning integral cone of codimension t has
dimension at most t(t+1)/2. At each step, making the quadrics singular
at an ordinary point costs at most the current generic polar rank and
strictly lowers that rank for the remaining quadrics. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

theorem nonzeroQuadric_spanningPair [CharZero k] {S : Set (Vec k n)} (spans : Submodule.span k S=⊤)
    {q : Poly k n} (hom : q.IsHomogeneous 2) (nz : q≠0) :
    ∃ p ∈ S, ∃ z ∈ S, p ⬝ᵥ genericGradient z q ≠ 0 := by
  by_contra! van
  have onS (z : Vec k n) (hz : z ∈ S) : genericGradient z q=0 :=
    spanning_dot_eq_zero spans fun p hp ↦ van p hp z hz
  have everywhere (z : Vec k n) : genericGradient z q=0 := by
    apply spanning_dot_eq_zero spans
    intro p hp
    rw [quadraticGradient_swap p z hom,onS p hp,dotProduct_zero]
  obtain ⟨A,_,rows,diag⟩ := quadric_gradient hom
  apply nz
  apply MvPolynomial.funext
  intro z
  have grad : A *ᵥ z = genericGradient z q := by
    funext i
    change A i ⬝ᵥ z = eval z (pderiv i q)
    rw [rows]
    simp [linForm,dotProduct]
  have eq := diag z
  rw [quad,grad,everywhere] at eq
  simpa using (mul_eq_zero.mp (show 2*eval z q=0 by simpa [dot] using eq.symm)).resolve_left
    (by norm_num : (2:k) ≠ 0)

private theorem genericPolar_pair (x : Vec L n) (p : Vec k n) (q : Poly k n) :
    aeval x (polar q p) = ∑ i,genericGradient x q i * algebraMap k L (p i) := by
  simp [polar,genericGradient,smul_eq_C_mul,mul_comm]

theorem spanningQuadrics_polarRank [CharZero k] {S : Set (Vec k n)}
    (spans : Submodule.span k S=⊤) (x : Vec L n)
    (generic : ∀ f : Poly k n, aeval x f=0 ↔ ∀ p ∈ S, eval p f=0)
    (W : Submodule k (Poly k n)) [Module.Finite k W] (hom : ∀ q ∈ W, q.IsHomogeneous 2) :
    let r := finrank L (conormalSpan x W)
    2*finrank k W ≤ r*(r+1) := by
  classical
  generalize eq : finrank L (conormalSpan x W) = r
  induction r using Nat.strong_induction_on generalizing W with
  | ind r ih =>
    by_cases bot : W=⊥
    · subst W
      simp
    obtain ⟨q,hq,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
    obtain ⟨p,hp,z,hz,witness⟩ := nonzeroQuadric_spanningPair spans (hom q hq) nz
    let e := (polarEvaluation (k := k) p).domRestrict W
    let U := e.ker.map W.subtype
    have below : U ≤ W := by rintro _ ⟨u,_,rfl⟩; exact u.property
    have : Module.Finite k U := Submodule.finiteDimensional_of_le below
    let cut : Vec L n →ₗ[L] L := Fintype.linearCombination L fun i ↦ algebraMap k L (p i)
    have evaluates (f : Poly k n) : cut (genericGradient x f)=aeval x (polar f p) :=
      (genericPolar_pair x p f).symm
    have inside : conormalSpan x U ≤ cut.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨f,⟨u,hu,rfl⟩,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [evaluates,(generic _)]
      intro y _
      have gy : eval y (polar u.val p) = p ⬝ᵥ genericGradient y u.val := by
        simp [polar,genericGradient,dotProduct,smul_eq_C_mul]
      change eval y (polar u.val p)=0
      rw [gy,quadraticGradient_swap p y (hom _ u.property),
        show genericGradient p u.val=0 from hu,dotProduct_zero]
    have nonzero : genericGradient x q ∉ cut.ker := by
      intro zero
      have van := ((generic _).mp ((evaluates q).symm.trans (LinearMap.mem_ker.mp zero))) z hz
      exact witness (by simpa [polar,genericGradient,dotProduct,smul_eq_C_mul] using van)
    have strict : conormalSpan x U < conormalSpan x W := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.image_mono below)) fun same ↦ nonzero ?_
      exact inside (same ▸ Submodule.subset_span ⟨q,hq,rfl⟩)
    let s := finrank L (conormalSpan x U)
    have lt : s < r := eq ▸ Submodule.finrank_lt_finrank_of_lt strict
    have smaller := ih s lt U (fun f hf ↦ hom f (below hf)) rfl
    have cost : finrank k e.range ≤ r := eq ▸ polarEvaluation_rank_le x p
      (fun f v ↦ (generic f).mp v p hp) W
    have kd : finrank k e.ker = finrank k U :=
      (Submodule.equivMapOfInjective W.subtype W.subtype_injective e.ker).finrank_eq
    have sum := e.finrank_range_add_finrank_ker
    rw [kd] at sum
    have prod := Nat.mul_le_mul (show s ≤ r-1 by omega) (show s+1 ≤ r by omega)
    have cancel : r-1+1=r := by omega
    nlinarith

/-- The Hilbert-function estimate and its consequence for a spanning singular component of
codimension two hold over every characteristic-zero field. -/
theorem quadraticIdealOfSpan_bound : Claim.quadraticIdealOfSpan := by
  apply quadraticIdealOfSpan_of_quadrics
  intro k _ _ _ n t S _ prime spans width dim
  let I := vanishingIdeal k S
  let A := Poly k n ⧸ I
  let : I.IsPrime := prime
  let : IsDomain A := inferInstanceAs (IsDomain (Poly k n ⧸ I))
  let L := FractionRing A
  let φ := (IsScalarTower.toAlgHom k A L).comp (Ideal.Quotient.mkₐ k I)
  let x (i : Fin n) := φ (X i)
  have evaluation : aeval x = φ := by ext i; simp [x]
  have generic (f : Poly k n) : aeval x f=0 ↔ ∀ p ∈ S, eval p f=0 := by
    rw [evaluation]
    change algebraMap A L (Ideal.Quotient.mk I f)=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective A L),Ideal.Quotient.eq_zero_iff_mem]
    rfl
  obtain ⟨d,a,dimension,ind⟩ := independent_projective_coordinates I
  have independent : AlgebraicIndependent k (x ∘ a) :=
    ind.map' (f := IsScalarTower.toAlgHom k A L) (IsFractionRing.injective A L)
  have rank := conormalSpan_finrank x (coneQuadrics S) (fun f hf ↦ (generic f).mpr hf.2) a independent
  have eq : d=n-t := by
    change ringKrullDim (Poly k n ⧸ I)=_ at dim
    exact_mod_cast dimension.symm.trans dim
  have upper : finrank L (conormalSpan x (coneQuadrics S)) ≤ t := by omega
  have twice := spanningQuadrics_polarRank spans x generic (coneQuadrics S) fun _ h ↦ h.1
  have bound := twice.trans (Nat.mul_le_mul upper (Nat.add_le_add_right upper 1))
  omega

end DimensionGrowth
